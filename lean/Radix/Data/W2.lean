import Radix.Space
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace Radix
open LiftP

def cW19 : Cfg := ⟨11, [[0, 1, 2, 3], [0, 4, 9], [0, 5, 8], [0, 6, 7], [1, 4, 10], [1, 5, 9], [1, 6, 8], [2, 4, 8], [2, 5, 10], [2, 7, 9], [3, 4, 7], [3, 5, 6], [3, 8, 10], [6, 9, 10]]⟩
def eW19 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 8 0 5 1 6 5 true, .int 3 0 1 5 6 8 true, .par 9 1 5 3, .int 10 3 8 6 9 3 true, .int 2 0 1 5 10 9 true, .int 4 0 9 1 10 2 true, .int 7 0 6 2 9 4 true]⟩
    us := []
    ts := [(4, 8, 2), (7, 3, 4)]
    ops := [.lin [(0, (decP [-9, 3, 0, 0, -6, 2, 0, 0, 11, 1, 0, 0, -19, 0, 0, 0])), (1, (decP [-9, 2, 0, 0, 3, 1, 0, 0, 8, 0, 0, 0]))], .dvs 2 19 [] (decP [1, 0, 0, 0])]
    fss := [[19]] }
def wW19 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨12, 13, 0⟩, ⟨18, 18, 0⟩, ⟨4, 1, 6⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨3, 2, 2⟩, ⟨1, 0, 1⟩, ⟨0, 1, 6⟩, ⟨7, 6, 1⟩]
theorem okW19 : eW19.ok cW19 = true := by decide +kernel
theorem srW19 : srB 19 cW19 wW19 = true := by decide +kernel
theorem smW19 : simpleB cW19 = true := by decide +kernel

def cW23 : Cfg := ⟨11, [[0, 1, 2], [0, 3, 10], [0, 4, 9], [0, 5, 8], [0, 6, 7], [1, 3, 7], [1, 4, 10], [1, 5, 9], [1, 6, 8], [2, 4, 5], [2, 6, 9], [2, 7, 8], [3, 4, 8], [3, 5, 6], [7, 9, 10]]⟩
def eW23 : ECert :=
  { ch := ⟨1, 2, 6, 7, [.int 0 1 2 6 7 2 true, .int 8 1 6 2 7 0 true, .par 3 1 7 8, .int 5 0 8 6 3 8 true, .int 9 2 6 1 5 3 true, .int 4 0 9 2 5 9 true, .int 10 0 3 7 9 4 true]⟩
    us := []
    ts := [(4, 8, 3), (10, 1, 4)]
    ops := [.lin [(0, (decP [22, 2, 0, 0, -6, 1, 0, 0, 21, 0, 0, 0])), (1, (decP [11, 1, 0, 0, -25, 0, 0, 0]))], .dvs 2 46 [] (decP [1, 0, 0, 0])]
    fss := [[2, 23]] }
def wW23 : List (V3 Int) := [⟨22, 22, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨7, 6, 6⟩, ⟨7, 13, 1⟩, ⟨16, 17, 22⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 0, 1⟩, ⟨0, 6, 1⟩, ⟨14, 8, 13⟩]
theorem okW23 : eW23.ok cW23 = true := by decide +kernel
theorem srW23 : srB 23 cW23 wW23 = true := by decide +kernel
theorem smW23 : simpleB cW23 = true := by decide +kernel

def cW29 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 10], [0, 6, 9], [0, 7, 8], [1, 5, 8], [1, 6, 7], [2, 5, 9], [2, 6, 8], [2, 10, 11], [3, 5, 7], [3, 6, 10], [4, 5, 6], [4, 8, 11], [4, 9, 10], [7, 9, 11]]⟩
def eW29 : ECert :=
  { ch := ⟨0, 2, 5, 6, [.int 4 0 2 5 6 2 true, .int 9 0 6 2 5 4 true, .int 10 0 5 4 9 6 true, .int 3 0 2 6 10 9 true, .par 1 0 2 10, .int 7 3 5 6 1 3 true, .int 8 2 6 0 7 1 true, .int 11 2 10 4 8 7 true]⟩
    us := []
    ts := [(8, 5, 1), (11, 7, 9)]
    ops := [.lin [(0, (decP [-36, 1, 0, 0, 69, 0, 0, 0])), (1, (decP [6, 1, 0, 0, -10, 0, 0, 0]))], .dvs 2 29 [] (decP [1, 0, 0, 0])]
    fss := [[29]] }
def wW29 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨1, 9, 0⟩, ⟨0, 1, 0⟩, ⟨1, 15, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 15, 21⟩, ⟨1, 9, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 28⟩, ⟨1, 22, 28⟩]
theorem okW29 : eW29.ok cW29 = true := by decide +kernel
theorem srW29 : srB 29 cW29 wW29 = true := by decide +kernel
theorem smW29 : simpleB cW29 = true := by decide +kernel

def cW31 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 10], [0, 6, 9], [0, 7, 8], [1, 5, 8], [1, 6, 7], [1, 9, 11], [2, 5, 6], [2, 8, 9], [3, 5, 11], [3, 6, 10], [3, 7, 9], [4, 6, 8], [4, 7, 11], [4, 9, 10]]⟩
def eW31 : ECert :=
  { ch := ⟨0, 2, 6, 8, [.int 4 0 2 6 8 2 true, .int 9 0 6 2 8 4 true, .par 3 0 2 9, .int 7 0 8 9 3 4 true, .int 10 4 9 6 3 7 true, .int 5 2 6 0 10 7 true, .int 1 0 2 6 7 5 true, .int 11 1 9 3 5 1 true]⟩
    us := []
    ts := [(1, 8, 5), (11, 4, 7)]
    ops := [.lin [(0, (decP [-33, 3, 0, 0, 85, 2, 0, 0, -62, 1, 0, 0, -31, 0, 0, 0])), (1, (decP [33, 1, 0, 0, 80, 0, 0, 0]))], .dvs 2 (-31) [] (decP [1, 0, 0, 0])]
    fss := [[31]] }
def wW31 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨1, 28, 0⟩, ⟨0, 1, 0⟩, ⟨1, 7, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 8⟩, ⟨0, 0, 1⟩, ⟨1, 28, 28⟩, ⟨1, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 7, 25⟩, ⟨1, 29, 21⟩]
theorem okW31 : eW31.ok cW31 = true := by decide +kernel
theorem srW31 : srB 31 cW31 wW31 = true := by decide +kernel
theorem smW31 : simpleB cW31 = true := by decide +kernel

end Radix
