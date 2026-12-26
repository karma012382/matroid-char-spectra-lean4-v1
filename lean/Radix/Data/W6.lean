import Radix.Space
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace Radix
open LiftP

def cW89 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 10], [0, 5, 9], [0, 6, 7, 8], [1, 4, 8], [1, 5, 7], [1, 6, 9], [2, 4, 9], [2, 5, 6], [3, 4, 7], [3, 8, 11], [3, 9, 10], [5, 8, 10], [6, 10, 11], [7, 9, 11]]⟩
def eW89 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 7 0 6 1 5 6 true, .int 9 0 5 1 6 7 true, .int 2 0 1 5 6 9 true, .par 4 2 9 7, .int 8 0 6 1 4 2 true, .int 3 0 1 7 4 8 true, .int 10 0 4 5 8 3 true, .int 11 3 8 6 10 3 true]⟩
    us := []
    ts := [(10, 9, 3), (11, 7, 9)]
    ops := [.lin [(0, (decP [156, 3, 0, 0, -30, 2, 0, 0, -350, 1, 0, 0, -75, 0, 0, 0])), (1, (decP [78, 2, 0, 0, 219, 1, 0, 0, -103, 0, 0, 0]))], .dvs 2 (-178) [] (decP [1, 0, 0, 0])]
    fss := [[2, 89]] }
def wW89 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 38, 0⟩, ⟨1, 64, 26⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 26, 26⟩, ⟨1, 0, 1⟩, ⟨1, 26, 5⟩, ⟨1, 21, 22⟩]
theorem okW89 : eW89.ok cW89 = true := by decide +kernel
theorem srW89 : srB 89 cW89 wW89 = true := by decide +kernel
theorem smW89 : simpleB cW89 = true := by decide +kernel

def cW97 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 9], [0, 5, 8], [0, 6, 7], [0, 10, 11], [1, 4, 7], [1, 5, 9], [1, 6, 8], [2, 4, 10], [2, 6, 9], [2, 7, 8], [3, 4, 6], [3, 5, 10], [3, 7, 11], [5, 6, 11], [8, 9, 10]]⟩
def eW97 : ECert :=
  { ch := ⟨1, 2, 6, 7, [.int 0 1 2 6 7 2 true, .int 8 1 6 2 7 0 true, .par 9 2 6 8, .int 4 1 7 0 9 8 true, .int 3 0 1 6 4 9 true, .int 5 0 8 1 9 3 true, .int 10 2 4 8 9 5 true, .int 11 0 10 3 7 10 true]⟩
    us := []
    ts := [(10, 3, 5), (11, 5, 6)]
    ops := [.lin [(0, (decP [-43, 3, 0, 0, 109, 2, 0, 0, -38, 1, 0, 0, 34, 0, 0, 0])), (1, (decP [43, 2, 0, 0, 63, 1, 0, 0, -97, 0, 0, 0]))], .dvs 2 (-97) [] (decP [1, 0, 0, 0])]
    fss := [[97]] }
def wW97 : List (V3 Int) := [⟨1, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 90, 0⟩, ⟨1, 90, 90⟩, ⟨1, 7, 91⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 13⟩, ⟨1, 74, 90⟩, ⟨1, 7, 26⟩]
theorem okW97 : eW97.ok cW97 = true := by decide +kernel
theorem srW97 : srB 97 cW97 wW97 = true := by decide +kernel
theorem smW97 : simpleB cW97 = true := by decide +kernel

end Radix
