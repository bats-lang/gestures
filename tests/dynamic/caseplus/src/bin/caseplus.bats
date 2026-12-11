(* caseplus -- every match in src/ and tests/ is case+ (bats-lang/gestures#67).

     caseplus ROOT
        scans every .bats file under ROOT/src and ROOT/tests, and the fixture
        ROOT/tests/dynamic/caseplus/plain-case.fixture (a name no walk takes
        for a source). A plain case (or case-) is not checked for
        exhaustiveness, so a choice could lose a case unseen. Comments,
        strings and inline C (%{ ... %}, whose switch has its own case) are
        skipped. A finding is a line of standard output, path:line: source,
        with the path from ROOT. The fixture's findings are printed and are
        no failure: the test's `expected` holds them, so a scan that no longer
        sees a plain case fails the comparison. Any finding in the walk
        gives exit status 1. *)

#include "share/atspre_staload.hats"

#use arith as AR
#use array as A
#use builder as B
#use env as E
#use file as F
#use result as R

(* ============================================================
   the scan of a text
   ============================================================ *)

(* The byte at i, or 0 at and past the end of the text *)
fn _at {l:agz}{n:pos}{len:nat | len <= n}{i:nat}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): int =
  if i < len then byte2int0($A.read<byte>(text, i)) else 0

(* The next place after i that is at most len, as far as k asks *)
fn _bound {len:nat}{i:nat | i < len}{k:nat | i < k}
  (len: int len, i: int i, k: int k): [j:nat | i < j; j <= len] int j =
  if k <= len then k else len

(* The byte before i, or 0 at the start of the text *)
fn _before {l:agz}{n:pos}{len:nat | len <= n}{i:nat}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): int =
  if i > 0 then _at(text, len, i - 1) else 0

fn _is_word (c: int): bool =
  (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c = 95

(* After the first %} at or after i (len when there is none) *)
fun _skip_c {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else if _at(text, len, i) = 37 && _at(text, len, i + 1) = 125 then _bound(len, i, i + 2)
  else _skip_c(text, len, i + 1)

(* The end of the line holding i: its newline, or len *)
fun _skip_line {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else if _at(text, len, i) = 10 then i
  else _skip_line(text, len, i + 1)

(* After the closing quote of the string whose first byte is at i (an escape takes the byte after it) *)
fun _skip_string {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else let
    val c = _at(text, len, i)
  in
    if c = 34 then _bound(len, i, i + 1)
    else if c = 92 then _skip_string(text, len, _bound(len, i, i + 2))
    else _skip_string(text, len, i + 1)
  end

(* Whether a plain case starts at i: the word case, not after a letter, a digit, an
   underscore or a $, and not before one of them or a + (case+ is the match that
   is checked) *)
fn _is_case {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i < len}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): bool =
  let
    val first = _at(text, len, i)
    val second = _at(text, len, i + 1)
    val third = _at(text, len, i + 2)
    val fourth = _at(text, len, i + 3)
  in
    if (first = 99) && (second = 97) && (third = 115) && (fourth = 101) then let
      val before = _before(text, len, i)
      val after = _at(text, len, i + 4)
    in
      if _is_word(before) || before = 36 then false
      else if _is_word(after) || after = 43 then false
      else true
    end
    else false
  end

(* The first plain case at or after i, or len; depth is the nesting of the comments (* *) *)
fun _next {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int)
  : [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else let
    val c = _at(text, len, i)
    val d = _at(text, len, i + 1)
  in
    if depth = 0 && c = 37 && d = 123 then let
      val start = _bound(len, i, i + 2)
    in _next(text, len, _skip_c(text, len, start), depth) end
    else if c = 40 && d = 42 then _next(text, len, _bound(len, i, i + 2), depth + 1)
    else if depth > 0 && c = 42 && d = 41 then _next(text, len, _bound(len, i, i + 2), depth - 1)
    else if depth > 0 then _next(text, len, i + 1, depth)
    else if c = 47 && d = 47 then let
      val start = _bound(len, i, i + 1)
    in _next(text, len, _skip_line(text, len, start), depth) end
    else if c = 34 then let
      val start = _bound(len, i, i + 1)
    in _next(text, len, _skip_string(text, len, start), depth) end
    else if _is_case(text, len, i) then i
    else _next(text, len, i + 1, depth)
  end

(* ============================================================
   the report of a finding
   ============================================================ *)

fun _print_range {l:agz}{n:pos}{i,stop:nat | i <= stop; stop <= n} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), i: int i, stop: int stop): void =
  if i >= stop then ()
  else let
    val () = print_char(int2char0(byte2int0($A.read<byte>(bytes, i))))
  in _print_range(bytes, i + 1, stop) end

(* The number of the line holding at: one more than the newlines before it *)
fun _line_number {l:agz}{n:pos}{at:nat | at <= n}{i:nat | i <= at} .<at - i>.
  (text: !$A.borrow(byte, l, n), at: int at, i: int i, lines: int): int =
  if i >= at then lines
  else if byte2int0($A.read<byte>(text, i)) = 10 then _line_number(text, at, i + 1, lines + 1)
  else _line_number(text, at, i + 1, lines)

(* The start of the line holding i *)
fun _line_start {l:agz}{n:pos}{i:nat | i <= n} .<i>.
  (text: !$A.borrow(byte, l, n), i: int i): [j:nat | j <= i] int j =
  if i <= 0 then 0
  else if byte2int0($A.read<byte>(text, i - 1)) = 10 then i
  else _line_start(text, i - 1)

(* The first byte of text[i, limit) that is not a blank, or limit *)
fun _skip_blanks {l:agz}{n:pos}{len:nat | len <= n}{limit:nat | limit <= len}{i:nat | i <= limit} .<limit - i>.
  (text: !$A.borrow(byte, l, n), len: int len, limit: int limit, i: int i)
  : [j:nat | i <= j; j <= limit] int j =
  if i >= limit then limit
  else if _at(text, len, i) = 32 || _at(text, len, i) = 9 then _skip_blanks(text, len, limit, i + 1)
  else i

(* path[shown, pn - 1): the path after the root; pn counts the zero that ends it *)
fn _print_path {l:agz}{pn:pos}{shown:nat | shown < pn}
  (path: !$A.borrow(byte, l, pn), pn: int pn, shown: int shown): void =
  _print_range(path, shown, pn - 1)

fn _print_finding {pl:agz}{pn:pos}{shown:nat | shown < pn}
  {tl:agz}{tn:pos}{len:nat | len <= tn}{at:nat | at < len}
  (path: !$A.borrow(byte, pl, pn), pn: int pn, shown: int shown,
   text: !$A.borrow(byte, tl, tn), len: int len, at: int at): void = let
  val () = _print_path(path, pn, shown)
  val () = print! (":", _line_number(text, at, 0, 1), ": ")
  val start = _skip_blanks(text, len, at, _line_start(text, at))
  val stop = _skip_line(text, len, at)
  val () = _print_range(text, start, stop)
in print_newline() end

(* Every plain case of text[first, len), found by the scan; how many were found, with found before *)
fun _report {pl:agz}{pn:pos}{shown:nat | shown < pn}
  {tl:agz}{tn:pos}{len:nat | len <= tn}{first:nat | first <= len} .<len - first>.
  (path: !$A.borrow(byte, pl, pn), pn: int pn, shown: int shown,
   text: !$A.borrow(byte, tl, tn), len: int len, first: int first, found: int): int = let
  val at = _next(text, len, first, 0)
in
  if at >= len then found
  else let
    val () = _print_finding(path, pn, shown, text, len, at)
    val next = _bound(len, at, at + 4)
  in _report(path, pn, shown, text, len, next, found + 1) end
end

(* A file that could not be read is a finding too: path: the words *)
fn _print_failure {l:agz}{pn:pos}{shown:nat | shown < pn}
  (path: !$A.borrow(byte, l, pn), pn: int pn, shown: int shown, words: string): int = let
  val () = _print_path(path, pn, shown)
  val () = println! (": ", words)
in 1 end

(* ============================================================
   the files
   ============================================================ *)

(* How reading a file ended: it all fit, it did not fit the builder, or a read failed *)
datavtype read_end =
  | Read_whole
  | Read_too_long
  | Read_failed of (string)

(* The bytes of the open file read to its end into out. A chunk that would take the builder past
   its room is not appended (nothing is cut): the outcome is Read_too_long. *)
fun _put_range {l:agz}{n:pos}{i,stop:nat | i <= stop; stop <= n}
  {used:nat | used + (stop - i) <= 524288} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), i: int i, stop: int stop,
   out: !$B.builder(used) >> $B.builder(used + (stop - i))): void =
  if i >= stop then ()
  else let
    val () = $B.put_char(out, $AR.low_byte(byte2int0($A.read<byte>(bytes, i))))
  in _put_range(bytes, i + 1, stop, out) end

fun _drain {used:nat | used <= 524288} .<524288 - used>.
  (fd: !$F.fd, out: !$B.builder(used) >> $B.builder_v): read_end = let
  val chunk = $A.alloc<byte>(4096)
in
  case+ $F.file_read(fd, chunk, 4096) of
  | ~$R.err(failure) => let
      val () = $A.free<byte>(chunk)
    in Read_failed($F.io_error_text(failure)) end
  | ~$R.ok(count) =>
    if count <= 0 then let val () = $A.free<byte>(chunk) in Read_whole() end
    else if $B.length(out) + count > 524288 then
      let val () = $A.free<byte>(chunk) in Read_too_long() end
    else let
      val @(frozen, view) = $A.freeze<byte>(chunk)
      val () = _put_range(view, 0, count, out)
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
    in _drain(fd, out) end
end

(* The findings of the file at the path: how many *)
fn _scan_file {pl:agz}{pn:pos | pn < 1048576}{shown:nat | shown < pn}
  (path: !$A.borrow(byte, pl, pn), pn: int pn, shown: int shown): int =
  case+ $F.file_open(path, pn, $F.ReadOnly(), $F.OpenExisting(), 0) of
  | ~$R.err(failure) => _print_failure(path, pn, shown, $F.io_error_text(failure))
  | ~$R.ok(fd) => let
      var text : $B.builder(0) = $B.create()
      val ended = _drain(fd, text)
      val () = $R.discard<int><$F.io_error>($F.file_close(fd))
      val @(array, used) = $B.to_arr(text)
      val @(frozen, view) = $A.freeze<byte>(array)
      val found =
        (case+ ended of
         | ~Read_whole() => _report(path, pn, shown, view, used, 0, 0)
         | ~Read_too_long() => _print_failure(path, pn, shown, "longer than the scan reads")
         | ~Read_failed(words) => _print_failure(path, pn, shown, words)): int
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
    in found end

(* ============================================================
   the paths and the walk
   ============================================================ *)

(* dst[at, at + count) := src[first, first + count) *)
fun _copy {sl,dl:agz}{sn,dn:nat}{first,count:nat | first + count <= sn}{at:nat | at + count <= dn}{i:nat | i <= count} .<count - i>.
  (src: !$A.borrow(byte, sl, sn), first: int first, dst: !$A.arr(byte, dl, dn), at: int at, count: int count, i: int i): void =
  if i >= count then ()
  else let
    val () = $A.set<byte>(dst, at + i, $A.read<byte>(src, first + i))
  in _copy(src, first, dst, at, count, i + 1) end

(* The path of the entry named name[0, k) of the directory at path, which ends with a zero *)
fn _join {pl:agz}{pn:pos}{nl:agz}{nn:nat}{k:nat | k <= nn; pn + k + 1 <= 1048576}
  (path: !$A.borrow(byte, pl, pn), pn: int pn, name: !$A.borrow(byte, nl, nn), k: int k)
  : [l:agz] $A.arr(byte, l, pn + k + 1) = let
  val child = $A.alloc<byte>(pn + k + 1)
  val () = _copy(path, 0, child, 0, pn - 1, 0)
  val () = $A.set<byte>(child, pn - 1, $A.int2byte(47))
  val () = _copy(name, 0, child, pn, k, 0)
in child end

(* The text of the string put after the path, as one path *)
fun _put_string {sl:agz}{sn:nat}{n:nat}{at:nat | at + n <= sn}{i:nat | i <= n} .<n - i>.
  (dst: !$A.arr(byte, sl, sn), at: int at, text: string n, n: int n, i: int i): void =
  if i >= n then ()
  else let
    val () = $A.set<byte>(dst, at + i, $A.int2byte($AR.byte_of_char(string_get_at(text, i))))
  in _put_string(dst, at, text, n, i + 1) end

fn _ends_bats {l:agz}{n:pos}{k:nat | k <= n}
  (name: !$A.borrow(byte, l, n), k: int k): bool =
  if k < 5 then false
  else
    byte2int0($A.read<byte>(name, k - 5)) = 46 && byte2int0($A.read<byte>(name, k - 4)) = 98
    && byte2int0($A.read<byte>(name, k - 3)) = 97 && byte2int0($A.read<byte>(name, k - 2)) = 116
    && byte2int0($A.read<byte>(name, k - 1)) = 115

(* Whether the name starts with a dot: . and .. are listed, and no source is in a hidden directory *)
fn _is_hidden {l:agz}{n:pos}{k:nat | k <= n}
  (name: !$A.borrow(byte, l, n), k: int k): bool =
  if k <= 0 then false else byte2int0($A.read<byte>(name, 0)) = 46

(* The findings of every .bats file in the entries of the directory at path, and of the
   directories below it: how many, with found before. A path longer than a file call takes
   is a finding. *)
fun _entries {pl:agz}{pn:pos | pn < 1048576}{shown:nat | shown < pn}{k:nat}{i:nat | i <= k}
  .<1048576 - pn, k - i>.
  (path: !$A.borrow(byte, pl, pn), pn: int pn, shown: int shown,
   es: !$F.entries(k), k: int k, i: int i, found: int): int =
  if i >= k then found
  else let
    val name = $A.alloc<byte>(1024)
    val length = $F.entries_name(es, i, name, 1024)
    val @(name_frozen, name_view) = $A.freeze<byte>(name)
    val here =
      (if _is_hidden(name_view, length) then 0
       else if pn + length + 1 >= 1048576 then _print_failure(path, pn, shown, "path too long for the scan")
       else let
         val child = _join(path, pn, name_view, length)
         val @(child_frozen, child_view) = $A.freeze<byte>(child)
         val cn = pn + length + 1
         val here =
           (case+ $F.file_info(child_view, cn) of
            | ~$F.FileInfoFailed(failure) =>
              _print_failure(child_view, cn, shown, $F.io_error_text(failure))
            | ~$F.FileInfo(kind, _, _, _) =>
              (case+ kind of
               | $F.Directory() =>
                 (case+ $F.dir_read(child_view, cn) of
                  | ~$R.err(failure) =>
                    _print_failure(child_view, cn, shown, $F.io_error_text(failure))
                  | ~$R.ok(below) => let
                      val inside = _entries(child_view, cn, shown, below, $F.entries_count(below), 0, 0)
                      val () = $F.entries_free(below)
                    in inside end)
               | $F.RegularFile() =>
                 (if _ends_bats(name_view, length) then _scan_file(child_view, cn, shown) else 0)
               | $F.Symlink() => 0
               | $F.OtherFile() => 0)): int
         val () = $A.drop<byte>(child_frozen, child_view)
         val () = $A.free<byte>($A.thaw<byte>(child_frozen))
       in here end): int
    val () = $A.drop<byte>(name_frozen, name_view)
    val () = $A.free<byte>($A.thaw<byte>(name_frozen))
  in _entries(path, pn, shown, es, k, i + 1, found + here) end

(* The findings of the directory at the path: how many *)
fn _walk {l:agz}{pn:pos | pn < 1048576}{shown:nat | shown < pn}
  (path: !$A.borrow(byte, l, pn), pn: int pn, shown: int shown): int =
  case+ $F.dir_read(path, pn) of
  | ~$R.err(failure) => _print_failure(path, pn, shown, $F.io_error_text(failure))
  | ~$R.ok(entries) => let
      val found = _entries(path, pn, shown, entries, $F.entries_count(entries), 0, 0)
      val () = $F.entries_free(entries)
    in found end

(* ============================================================
   the program
   ============================================================ *)

(* The first byte after the first zero: where the argument after the program's name starts *)
fun _find_byte {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, wanted: int)
  : [j:nat | i <= j; j <= limit] int j =
  if i >= limit then i
  else if byte2int0($A.read<byte>(bytes, i)) = wanted then i
  else _find_byte(bytes, limit, i + 1, wanted)

(* The argument args[start, stop) as a path that ends with a zero *)
fn _root_path {l:agz}{n:pos | n <= 4096}{start,stop:nat | start <= stop; stop <= n}
  (args: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : [rl:agz] $A.arr(byte, rl, stop - start + 1) = let
  val root = $A.alloc<byte>(stop - start + 1)
  val () = _copy(args, start, root, 0, stop - start, 0)
in root end

(* The path with the text added, as a path of its own that ends with a zero *)
fn _with {l:agz}{pn:pos | pn <= 4097}{sn:pos | sn <= 64}
  (path: !$A.borrow(byte, l, pn), pn: int pn, text: string sn)
  : [rl:agz] @($A.arr(byte, rl, pn + sn), int (pn + sn)) = let
  val sn = g1u2i(string1_length(text))
  val joined = $A.alloc<byte>(pn + sn)
  val () = _copy(path, 0, joined, 0, pn - 1, 0)
  val () = _put_string(joined, pn - 1, text, sn, 0)
in @(joined, pn + sn) end

fn _run {l:agz}{n:pos | n <= 4096}{args_len:nat | args_len <= n}
  (args: !$A.borrow(byte, l, n), args_len: int args_len): int = let
  val program_stop = _find_byte(args, args_len, 0, 0)
in
  if program_stop + 1 >= args_len then let
    val () = prerrln! ("usage: caseplus ROOT")
  in 2 end
  else let
    val start = program_stop + 1
    val stop = _find_byte(args, args_len, start, 0)
    val root = _root_path(args, start, stop)
    val @(root_frozen, root_view) = $A.freeze<byte>(root)
    val rn = stop - start + 1
    val @(fixture, fixture_n) = _with(root_view, rn, "/tests/dynamic/caseplus/plain-case.fixture")
    val @(fixture_frozen, fixture_view) = $A.freeze<byte>(fixture)
    val _ = _scan_file(fixture_view, fixture_n, rn)
    val () = $A.drop<byte>(fixture_frozen, fixture_view)
    val () = $A.free<byte>($A.thaw<byte>(fixture_frozen))
    val @(source, source_n) = _with(root_view, rn, "/src")
    val @(source_frozen, source_view) = $A.freeze<byte>(source)
    val in_source = _walk(source_view, source_n, rn)
    val () = $A.drop<byte>(source_frozen, source_view)
    val () = $A.free<byte>($A.thaw<byte>(source_frozen))
    val @(tests, tests_n) = _with(root_view, rn, "/tests")
    val @(tests_frozen, tests_view) = $A.freeze<byte>(tests)
    val in_tests = _walk(tests_view, tests_n, rn)
    val () = $A.drop<byte>(tests_frozen, tests_view)
    val () = $A.free<byte>($A.thaw<byte>(tests_frozen))
    val () = $A.drop<byte>(root_frozen, root_view)
    val () = $A.free<byte>($A.thaw<byte>(root_frozen))
  in
    if in_source + in_tests = 0 then let
      val () = println! ("ok   every match is case+")
    in 0 end
    else let
      val () = println! ("FAIL case+: a match without + is not checked for exhaustiveness")
    in 1 end
  end
end

implement main0 () = let
  val buffer = $A.alloc<byte>(4096)
  val length =
    (case+ $E.args_read(buffer, 4096) of
     | ~$R.some(count) => count
     | ~$R.none() => 0): [count:nat | count <= 4096] int count
  val @(frozen, view) = $A.freeze<byte>(buffer)
  val status = _run(view, length)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  if status = 0 then () else exit_void(status)
end
