import Radix.Space
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace Radix
open LiftP

def cW71 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 10], [0, 5, 9], [0, 6, 7, 8], [1, 4, 8], [1, 5, 7], [1, 6, 9], [2, 4, 6], [2, 5, 8], [2, 9, 11], [3, 4, 9], [3, 7, 10], [4, 7, 11], [5, 6, 10], [8, 10, 11]]⟩
def eW71 : ECert :=
  { ch := ⟨0, 1, 4, 6, [.int 2 0 1 4 6 1 true, .int 8 0 6 1 4 2 true, .par 3 0 1 8, .int 9 1 6 4 3 8 true, .int 5 2 8 0 9 3 true, .int 7 0 6 1 5 9 true, .int 10 0 4 6 5 7 true, .int 11 2 9 4 7 10 true]⟩
    us := []
    ts := [(10, 3, 7), (11, 8, 10)]
    ops := [.lin [(0, (decP [-18, 2, 0, 0, 35, 1, 0, 0, -57, 0, 0, 0])), (1, (decP [-18, 2, 0, 0, 17, 1, 0, 0, 32, 0, 0, 0]))], .dvs 2 71 [] (decP [1, 0, 0, 0])]
    fss := [[71]] }
def wW71 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 5, 0⟩, ⟨0, 0, 1⟩, ⟨1, 19, 18⟩, ⟨1, 1, 1⟩, ⟨1, 18, 18⟩, ⟨0, 1, 1⟩, ⟨1, 5, 1⟩, ⟨1, 0, 4⟩, ⟨1, 18, 22⟩]
theorem okW71 : eW71.ok cW71 = true := by decide +kernel
theorem srW71 : srB 71 cW71 wW71 = true := by decide +kernel
theorem smW71 : simpleB cW71 = true := by decide +kernel

def cW73 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 10], [0, 5, 9], [0, 6, 7, 8], [1, 4, 8], [1, 5, 7], [1, 6, 9], [1, 10, 11], [2, 4, 5], [2, 6, 10], [2, 7, 9], [3, 4, 9], [3, 7, 11], [3, 8, 10], [5, 8, 11]]⟩
def eW73 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 7 0 6 1 5 6 true, .int 9 0 5 1 6 7 true, .int 2 0 1 7 9 6 true, .par 10 2 6 9, .int 4 2 5 0 10 2 true, .int 3 0 1 9 4 10 true, .int 8 0 6 1 4 3 true, .int 11 1 10 3 7 8 true]⟩
    us := []
    ts := [(8, 3, 10), (11, 5, 8)]
    ops := [.lin [(0, (decP [153, 2, 0, 0, -63, 1, 0, 0, 55, 0, 0, 0])), (1, (decP [-102, 2, 0, 0, -128, 1, 0, 0, 73, 0, 0, 0]))], .dvs 2 73 [] (decP [1, 0, 0, 0])]
    fss := [[73]] }
def wW73 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 72, 0⟩, ⟨1, 56, 0⟩, ⟨1, 72, 31⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 31, 31⟩, ⟨1, 0, 1⟩, ⟨1, 22, 48⟩, ⟨1, 31, 48⟩]
theorem okW73 : eW73.ok cW73 = true := by decide +kernel
theorem srW73 : srB 73 cW73 wW73 = true := by decide +kernel
theorem smW73 : simpleB cW73 = true := by decide +kernel

def cW79 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 9], [0, 5, 8], [0, 6, 7], [1, 4, 7], [1, 5, 9], [1, 6, 8], [2, 4, 10], [2, 5, 6], [2, 7, 8], [2, 9, 11], [3, 4, 6], [3, 8, 10], [5, 7, 11], [6, 10, 11], [7, 9, 10]]⟩
def eW79 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 2 0 1 5 6 1 true, .int 8 0 5 1 6 2 true, .int 7 0 6 2 8 6 true, .par 9 1 5 7, .int 4 1 7 0 9 7 true, .int 3 0 1 6 4 9 true, .int 10 2 4 7 9 3 true, .int 11 2 9 5 7 10 true]⟩
    us := []
    ts := [(10, 8, 3), (11, 6, 10)]
    ops := [.lin [(0, (decP [258, 2, 0, 0, 388, 1, 0, 0, 478, 0, 0, 0])), (1, (decP [-645, 2, 0, 0, 320, 1, 0, 0, -158, 0, 0, 0]))], .dvs 2 316 [] (decP [1, 0, 0, 0])]
    fss := [[2, 2, 79]] }
def wW79 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 18, 0⟩, ⟨1, 49, 40⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 40, 40⟩, ⟨1, 0, 1⟩, ⟨0, 1, 25⟩, ⟨1, 7, 5⟩, ⟨1, 40, 27⟩]
theorem okW79 : eW79.ok cW79 = true := by decide +kernel
theorem srW79 : srB 79 cW79 wW79 = true := by decide +kernel
theorem smW79 : simpleB cW79 = true := by decide +kernel

def cW83 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 10], [0, 5, 9], [0, 6, 7, 8], [1, 4, 7], [1, 5, 10], [1, 6, 9], [2, 4, 8], [2, 7, 9], [2, 10, 11], [3, 4, 5], [3, 6, 10], [3, 7, 11], [5, 6, 11], [8, 9, 10]]⟩
def eW83 : ECert :=
  { ch := ⟨0, 1, 4, 5, [.int 10 0 4 1 5 4 true, .int 3 0 1 4 5 10 true, .par 9 0 5 3, .int 6 3 10 1 9 3 true, .int 7 1 4 0 6 9 true, .int 8 0 6 10 9 7 true, .int 2 0 1 4 8 7 true, .int 11 2 10 3 7 2 true]⟩
    us := []
    ts := [(2, 7, 9), (11, 5, 6)]
    ops := [.lin [(0, (decP [57, 3, 0, 0, 90, 2, 0, 0, 39, 1, 0, 0, 106, 0, 0, 0])), (1, (decP [-57, 3, 0, 0, 81, 2, 0, 0, 60, 1, 0, 0, 83, 0, 0, 0]))], .dvs 2 (-83) [] (decP [1, 0, 0, 0])]
    fss := [[83]] }
def wW83 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 44, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 20, 64⟩, ⟨0, 1, 53⟩, ⟨1, 44, 8⟩, ⟨1, 64, 64⟩, ⟨1, 0, 1⟩, ⟨1, 15, 78⟩]
theorem okW83 : eW83.ok cW83 = true := by decide +kernel
theorem srW83 : srB 83 cW83 wW83 = true := by decide +kernel
theorem smW83 : simpleB cW83 = true := by decide +kernel

end Radix
