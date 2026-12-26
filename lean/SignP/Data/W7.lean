import SignP.Kit
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000
namespace SignP
open LiftP DesignKit

theorem prime7 : IsPrime 7 := prime_of (by decide) (by decide +kernel)

def cf7 : Cfg := ⟨11, [[0, 1, 2, 3], [0, 4, 9], [0, 5, 8], [0, 6, 7], [1, 4, 10], [1, 5, 9], [1, 6, 8], [2, 4, 8], [2, 5, 6], [3, 4, 5], [3, 8, 10], [5, 7, 10], [6, 9, 10], [7, 8, 9]]⟩

def pts7 : List (V3 Int) := [⟨1, 0, 0⟩, ⟨4, 5, 0⟩, ⟨0, 1, 0⟩, ⟨6, 6, 0⟩, ⟨0, 0, 1⟩, ⟨1, 1, 1⟩, ⟨4, 2, 4⟩, ⟨4, 6, 5⟩, ⟨0, 1, 1⟩, ⟨1, 0, 5⟩, ⟨4, 5, 1⟩]

def cert7 : WCert where
  ch := ⟨0, 2, 4, 5, [.int 3 0 2 4 5 2 true, .int 8 0 5 2 4 3 true, .par 9 0 4 8, .int 1 0 2 5 9 8 true, .int 10 3 8 4 1 9 true, .int 6 2 5 8 1 10 true, .int 7 0 6 5 10 6 true]⟩
  us := []
  ts := [(6, 9, 10), (7, 8, 9)]
  ops := [.lin [(0, [(⟨2, 0, 0⟩, -16), (⟨1, 0, 0⟩, 14), (⟨0, 0, 0⟩, 7)]), (1, [(⟨2, 0, 0⟩, -8), (⟨1, 0, 0⟩, 3), (⟨0, 0, 0⟩, 17)])], .dvs 2 7 [] [(⟨0, 0, 0⟩, 1)]]
  two := false
  ops2 := []

def tab7 : Nat :=
  18754157770563622897928532051535571352356872916582340656967996215119889261476165719632183359234935762073802920667128307990885652434928795054326090234892338693693736224588447900703875867046233745085999594034276322624554368677532633681754872457906586849346163544748665334886167523440791572926042688804031013085298645936299140416070049917789236788689695702186987065313964124353220039835200046052361276641499986486509301792618937727292694900204444534841558451717750656140463819430409463919582170079954301112207028092299021392080775635841041442326925498165315701368639670777052031402615143637342366713517672589062710873168826941348355973757697220007429695427039284536818830712024377297934499465302444669069065746940611794469007068721162178923248823811596640398153611734677065379320332068569449758720

theorem real7 : realB intCR (redZ prime7).z cf7 pts7 = true := by decide +kernel
theorem certOK7 : cert7.ok cf7 7 = true := by decide +kernel
theorem alt7 : altB cf7 tab7 = true := by decide +kernel
theorem gp7 : gpB 11 tab7 = true := by decide +kernel
theorem simp7 : simpB cf7 = true := by decide +kernel

def W7 : Mat3 11 := cfgM cf7 ⟨_, _, _, realB_sound (redZ prime7) real7⟩ (ne_of 0 2 4 (by decide +kernel))
theorem W7_main : Witness 7 7 W7 :=
  kit (realB_sound (redZ prime7) real7) (Zp_card prime7) (Zp_char prime7) certOK7 alt7 gp7 simp7 _ _

end SignP
