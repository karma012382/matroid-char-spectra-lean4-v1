import Radix.Space
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace Radix
open LiftP

def cW53 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 10], [0, 5, 9], [0, 6, 7, 8], [1, 4, 8], [1, 5, 7], [1, 6, 9], [2, 4, 7], [2, 5, 6], [2, 10, 11], [3, 4, 9], [3, 6, 10], [4, 6, 11], [5, 8, 10], [7, 9, 11]]⟩
def eW53 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 2 0 1 5 6 1 true, .int 7 0 6 1 5 2 true, .int 9 0 5 1 6 7 true, .par 3 0 1 9, .int 4 2 7 9 3 7 true, .int 8 0 6 1 4 3 true, .int 10 0 4 5 8 4 true, .int 11 2 10 4 6 10 true]⟩
    us := []
    ts := [(10, 6, 3), (11, 7, 9)]
    ops := [.lin [(0, (decP [-37, 2, 0, 0, 252, 1, 0, 0, 395, 0, 0, 0])), (1, (decP [37, 2, 0, 0, 118, 1, 0, 0, -29, 0, 0, 0]))], .dvs 2 424 [] (decP [1, 0, 0, 0])]
    fss := [[2, 2, 2, 53]] }
def wW53 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 36, 0⟩, ⟨1, 22, 21⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 21, 21⟩, ⟨1, 0, 1⟩, ⟨1, 21, 8⟩, ⟨1, 33, 34⟩]
theorem okW53 : eW53.ok cW53 = true := by decide +kernel
theorem srW53 : srB 53 cW53 wW53 = true := by decide +kernel
theorem smW53 : simpleB cW53 = true := by decide +kernel

def cW59 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 8], [0, 6, 7], [0, 10, 11], [1, 5, 9], [1, 6, 8], [1, 7, 11], [2, 5, 7], [2, 6, 9], [3, 5, 10], [3, 7, 8], [4, 5, 6], [4, 7, 10], [4, 9, 11], [8, 9, 10]]⟩
def eW59 : ECert :=
  { ch := ⟨0, 2, 5, 6, [.int 4 0 2 5 6 2 true, .int 7 0 6 2 5 4 true, .par 3 0 2 7, .int 8 0 5 7 3 4 true, .int 10 4 7 5 3 8 true, .int 1 0 2 6 8 10 true, .int 9 2 6 5 1 10 true, .int 11 0 10 1 7 9 true]⟩
    us := []
    ts := [(9, 8, 10), (11, 4, 9)]
    ops := [.lin [(0, (decP [28, 2, 0, 0, 23, 1, 0, 0, -86, 0, 0, 0])), (1, (decP [28, 2, 0, 0, -5, 1, 0, 0, 59, 0, 0, 0]))], .dvs 2 (-59) [] (decP [1, 0, 0, 0])]
    fss := [[59]] }
def wW59 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨1, 28, 0⟩, ⟨0, 1, 0⟩, ⟨1, 23, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 36⟩, ⟨1, 28, 1⟩, ⟨1, 23, 22⟩, ⟨1, 54, 26⟩]
theorem okW59 : eW59.ok cW59 = true := by decide +kernel
theorem srW59 : srB 59 cW59 wW59 = true := by decide +kernel
theorem smW59 : simpleB cW59 = true := by decide +kernel

def cW61 : Cfg := ⟨12, [[0, 1, 2, 3], [0, 4, 10], [0, 5, 9], [0, 6, 7, 8], [1, 4, 8], [1, 5, 7], [1, 6, 9], [1, 10, 11], [2, 4, 6], [2, 5, 10], [2, 7, 9], [3, 5, 8], [3, 9, 10], [4, 7, 11], [8, 9, 11]]⟩
def eW61 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 7 0 6 1 5 6 true, .int 9 0 5 1 6 7 true, .int 2 0 1 7 9 6 true, .par 8 0 6 2, .int 3 0 1 5 8 2 true, .int 10 2 5 9 3 8 true, .int 4 2 6 0 10 3 true, .int 11 1 10 4 7 10 true]⟩
    us := []
    ts := [(4, 1, 8), (11, 8, 9)]
    ops := [.lin [(0, (decP [760, 2, 0, 0, 1803, 1, 0, 0, 755, 0, 0, 0])), (1, (decP [456, 1, 0, 0, -347, 0, 0, 0]))], .dvs 2 (-61) [] (decP [1, 0, 0, 0])]
    fss := [[61]] }
def wW61 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 60, 0⟩, ⟨1, 28, 0⟩, ⟨1, 55, 28⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 28, 28⟩, ⟨1, 0, 1⟩, ⟨1, 60, 25⟩, ⟨1, 52, 25⟩]
theorem okW61 : eW61.ok cW61 = true := by decide +kernel
theorem srW61 : srB 61 cW61 wW61 = true := by decide +kernel
theorem smW61 : simpleB cW61 = true := by decide +kernel

def cW67 : Cfg := ⟨12, [[0, 1, 2, 3, 4], [0, 5, 8], [0, 6, 7], [0, 10, 11], [1, 5, 9], [1, 6, 8], [2, 5, 7], [2, 6, 9], [2, 8, 11], [3, 5, 10], [3, 7, 8], [4, 5, 6], [4, 7, 10], [4, 9, 11], [8, 9, 10]]⟩
def eW67 : ECert :=
  { ch := ⟨0, 2, 5, 6, [.int 4 0 2 5 6 2 true, .int 7 0 6 2 5 4 true, .par 3 0 2 7, .int 8 0 5 7 3 4 true, .int 10 4 7 5 3 8 true, .int 1 0 2 6 8 10 true, .int 9 2 6 5 1 10 true, .int 11 0 10 2 8 9 true]⟩
    us := []
    ts := [(9, 8, 10), (11, 4, 9)]
    ops := [.lin [(0, (decP [30, 2, 0, 0, 87, 1, 0, 0, -32, 0, 0, 0])), (1, (decP [30, 2, 0, 0, -3, 1, 0, 0, 67, 0, 0, 0]))], .dvs 2 (-67) [] (decP [1, 0, 0, 0])]
    fss := [[67]] }
def wW67 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨1, 52, 0⟩, ⟨0, 1, 0⟩, ⟨1, 20, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨1, 0, 47⟩, ⟨1, 52, 1⟩, ⟨1, 20, 19⟩, ⟨1, 53, 47⟩]
theorem okW67 : eW67.ok cW67 = true := by decide +kernel
theorem srW67 : srB 67 cW67 wW67 = true := by decide +kernel
theorem smW67 : simpleB cW67 = true := by decide +kernel

end Radix
