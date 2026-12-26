import Radix.Space
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace Radix
open LiftP

def cW7 : Cfg := ⟨11, [[0, 1, 4, 10], [0, 2, 5], [0, 3, 7], [1, 2, 7, 9], [1, 3, 5, 6], [2, 3, 4], [2, 6, 8, 10], [4, 6, 7], [4, 8, 9], [5, 7, 8], [5, 9, 10]]⟩
def eW7 : ECert :=
  { ch := ⟨0, 1, 2, 3, [.int 4 0 1 2 3 1 true, .int 5 0 2 1 3 4 true, .int 7 0 3 1 2 5 true, .int 6 1 3 4 7 5 true, .int 8 2 6 5 7 6 true, .int 9 1 2 4 8 6 true, .int 10 0 1 2 6 9 true]⟩
    us := []
    ts := [(10, 5, 9)]
    ops := [.dvs 0 7 [] (decP [1, 0, 0, 0])]
    fss := [[7]] }
def wW7 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨1, 2, 1⟩, ⟨0, 1, 1⟩, ⟨1, 2, 3⟩, ⟨0, 1, 3⟩, ⟨1, 2, 0⟩]
theorem okW7 : eW7.ok cW7 = true := by decide +kernel
theorem srW7 : srB 7 cW7 wW7 = true := by decide +kernel
theorem smW7 : simpleB cW7 = true := by decide +kernel

def cW11 : Cfg := ⟨11, [[0, 1, 4, 7], [0, 2, 5, 8], [0, 3, 6], [1, 2, 6, 9], [1, 3, 5], [2, 3, 4], [3, 7, 8], [4, 5, 10], [4, 8, 9], [5, 6, 7], [6, 8, 10], [7, 9, 10]]⟩
def eW11 : ECert :=
  { ch := ⟨0, 1, 2, 3, [.int 4 0 1 2 3 1 true, .int 5 0 2 1 3 4 true, .int 6 0 3 1 2 5 true, .int 7 0 1 5 6 4 true, .int 8 0 2 3 7 6 true, .int 9 1 2 4 8 7 true, .int 10 4 5 6 8 9 true]⟩
    us := []
    ts := [(10, 7, 9)]
    ops := [.dvs 0 11 [] (decP [1, 0, 0, 0])]
    fss := [[11]] }
def wW11 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 10, 0⟩, ⟨2, 0, 1⟩, ⟨0, 2, 10⟩, ⟨4, 1, 3⟩]
theorem okW11 : eW11.ok cW11 = true := by decide +kernel
theorem srW11 : srB 11 cW11 wW11 = true := by decide +kernel
theorem smW11 : simpleB cW11 = true := by decide +kernel

def cW13 : Cfg := ⟨11, [[0, 1, 4, 7], [0, 2, 5, 9], [0, 3, 6], [0, 8, 10], [1, 2, 6], [1, 3, 5], [1, 9, 10], [2, 3, 4], [2, 7, 8], [3, 8, 9], [4, 5, 8], [4, 6, 10], [5, 6, 7]]⟩
def eW13 : ECert :=
  { ch := ⟨0, 1, 2, 3, [.int 4 0 1 2 3 1 true, .int 5 0 2 1 3 4 true, .int 6 0 3 1 2 5 true, .int 7 0 1 5 6 4 true, .int 8 2 7 4 5 7 true, .int 9 0 2 3 8 7 true, .int 10 0 8 1 9 8 true]⟩
    us := []
    ts := [(10, 4, 6)]
    ops := [.dvs 0 (-13) [] (decP [1, 0, 0, 0])]
    fss := [[13]] }
def wW13 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 12, 0⟩, ⟨1, 12, 2⟩, ⟨2, 0, 3⟩, ⟨4, 10, 6⟩]
theorem okW13 : eW13.ok cW13 = true := by decide +kernel
theorem srW13 : srB 13 cW13 wW13 = true := by decide +kernel
theorem smW13 : simpleB cW13 = true := by decide +kernel

def cW17 : Cfg := ⟨11, [[0, 1, 2, 3], [0, 4, 10], [0, 5, 9], [0, 6, 7, 8], [1, 4, 8], [1, 5, 7], [1, 6, 9], [2, 4, 6], [2, 5, 10], [2, 7, 9], [3, 4, 5], [3, 7, 10], [8, 9, 10]]⟩
def eW17 : ECert :=
  { ch := ⟨0, 1, 5, 6, [.int 7 0 6 1 5 6 true, .int 9 0 5 1 6 7 true, .int 2 0 1 7 9 6 true, .par 4 2 6 9, .int 8 0 6 1 4 2 true, .int 10 2 5 0 4 8 true, .int 3 0 1 5 4 10 true]⟩
    us := []
    ts := [(10, 9, 8), (3, 7, 10)]
    ops := [.lin [(0, (decP [6, 1, 0, 0, 17, 0, 0, 0])), (1, (decP [-12, 1, 0, 0, 2, 0, 0, 0]))], .dvs 2 17 [] (decP [1, 0, 0, 0])]
    fss := [[17]] }
def wW17 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨16, 1, 0⟩, ⟨4, 2, 0⟩, ⟨13, 15, 14⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨0, 1, 1⟩, ⟨13, 14, 14⟩, ⟨1, 0, 1⟩, ⟨15, 2, 3⟩]
theorem okW17 : eW17.ok cW17 = true := by decide +kernel
theorem srW17 : srB 17 cW17 wW17 = true := by decide +kernel
theorem smW17 : simpleB cW17 = true := by decide +kernel

end Radix
