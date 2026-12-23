module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Walk

/-! The masses of legs and arms at one site for arbitrary windows. They agree with the operators of the comparison, and each of them is monotone and linear in every window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P : Type}

namespace Place
variable (A : Place P) (x : A.I)

/-- The mass of a leg from x to the window a. -/
def legMass (a : A.I → ℝ) : ℝ := A.single x * weigh a fun c => walk A.graph [(x,c)]

/-- The mass of an arm from x through a mark in ψ to the window b. -/
def armMass (ψ b : A.I → ℝ) : ℝ := A.single x * weigh ψ fun y => weigh b fun c =>
  walk A.graph [(x,y),(y,c)]

/-- Two legs from x to the windows a and a'. -/
def legLeg (a a' : A.I → ℝ) : ℝ := A.double x * weigh a fun c => weigh a' fun c' =>
  walk A.graph [(x,c),(x,c')]

/-- A leg from x to a and an arm from x through ψ to b. -/
def legArm (a ψ b : A.I → ℝ) : ℝ := A.double x * weigh a fun c => weigh ψ fun y => weigh b fun c' =>
  walk A.graph [(x,c),(x,y),(y,c')]

/-- Two arms from x, through ψ to b and through ψ' to b'. -/
def armArm (ψ b ψ' b' : A.I → ℝ) : ℝ := A.double x * weigh ψ fun y => weigh b fun c =>
  weigh ψ' fun y' => weigh b' fun c' => walk A.graph [(x,y),(y,c),(x,y'),(y',c')]

/-- A leg from x to a and a path from x through ψ and then ψ' to b. -/
def legTail (a ψ ψ' b : A.I → ℝ) : ℝ := A.double x * weigh a fun c => weigh ψ fun y =>
  weigh ψ' fun y' => weigh b fun c' => walk A.graph [(x,c),(x,y),(y,y'),(y',c')]

variable {A x} {a a' ψ ψ' b b' : A.I → ℝ}

theorem legMass_eq (ha : 0 ≤ a) : worth A (A.single x) (mix A.graph (spot x) a) = A.legMass x a :=
  congrArg (A.single x * ·) (nu_leg ha ENNReal.one_ne_top (run_below A.graph []) x)

theorem armMass_eq (hψ : 0 ≤ ψ) (hb : 0 ≤ b) :
    worth A (A.single x) (arm A.graph (spot x) ψ b) = A.armMass x ψ b :=
  congrArg (A.single x * ·) (nu_arm hψ hb ENNReal.one_ne_top (run_below A.graph [])
    (run_measurable A.graph []) x)

theorem legLeg_eq (ha : 0 ≤ a) (ha' : 0 ≤ a') : A.double x * nu A.graph
    (act (mix A.graph (spot x) a) (act (mix A.graph (spot x) a') (Z A.graph))) =
      A.legLeg x a a' := by
  have h := run_below A.graph
  have hm := run_measurable A.graph
  refine congrArg (A.double x * ·) ?_
  rw [show Z A.graph = run A.graph [] from rfl,nu_leg ha (ENNReal.mul_ne_top ENNReal.one_ne_top ENNReal.ofReal_ne_top)
    ((capped_mix (spot_nonneg x) ha').act (h []))]
  refine congrArg (weigh a) (funext fun c => ?_)
  rw [act_comm _ _ (hm [])]
  refine (nu_leg ha' ENNReal.one_ne_top (h [(x,c)]) x).trans ?_
  exact congrArg (weigh a') (funext fun c' => congrArg (nu A.graph)
    (run_perm A.graph (l := [(x,c'),(x,c)]) (.swap ..)))

theorem legArm_eq (ha : 0 ≤ a) (hψ : 0 ≤ ψ) (hb : 0 ≤ b) : A.double x * nu A.graph
    (act (mix A.graph (spot x) a) (act (arm A.graph (spot x) ψ b) (Z A.graph))) =
      A.legArm x a ψ b := by
  have h := run_below A.graph
  have hm := run_measurable A.graph
  obtain ⟨e,he,hE⟩ := capped_arm A.graph (ψ := ψ) (spot_nonneg x) hb
  refine congrArg (A.double x * ·) ?_
  rw [show Z A.graph = run A.graph [] from rfl,nu_leg ha (ENNReal.mul_ne_top ENNReal.one_ne_top he) (hE.act (h []))]
  refine congrArg (weigh a) (funext fun c => ?_)
  rw [act_comm _ _ (hm [])]
  refine (nu_arm hψ hb ENNReal.one_ne_top (h [(x,c)]) (hm [(x,c)]) x).trans ?_
  refine congrArg (weigh ψ) (funext fun y => congrArg (weigh b) (funext fun c' =>
    congrArg (nu A.graph) (run_perm A.graph (l := [(x,y),(y,c'),(x,c)]) ?_)))
  exact (List.perm_append_comm (l₁ := [(x,y),(y,c')]) (l₂ := [(x,c)]))

theorem armArm_eq (hψ : 0 ≤ ψ) (hb : 0 ≤ b) (hψ' : 0 ≤ ψ') (hb' : 0 ≤ b') :
    A.double x * nu A.graph
      (act (arm A.graph (spot x) ψ b) (act (arm A.graph (spot x) ψ' b') (Z A.graph))) =
        A.armArm x ψ b ψ' b' := by
  have h := run_below A.graph
  have hm := run_measurable A.graph
  obtain ⟨e,he,hE⟩ := capped_arm A.graph (ψ := ψ') (spot_nonneg x) hb'
  refine congrArg (A.double x * ·) ?_
  rw [show Z A.graph = run A.graph [] from rfl,nu_arm hψ hb (ENNReal.mul_ne_top ENNReal.one_ne_top he) (hE.act (h []))
    (measurable_act _ (hm []))]
  refine congrArg (weigh ψ) (funext fun y => congrArg (weigh b) (funext fun c => ?_))
  rw [act_comm _ _ (hm []),act_comm (bare A.graph x y) _ (measurable_act _ (hm []))]
  refine (nu_arm hψ' hb' ENNReal.one_ne_top (h [(x,y),(y,c)]) (hm [(x,y),(y,c)]) x).trans ?_
  exact congrArg (weigh ψ') (funext fun y' => congrArg (weigh b') (funext fun c' =>
    congrArg (nu A.graph) (run_perm A.graph (l := [(x,y'),(y',c'),(x,y),(y,c)])
      (List.perm_append_comm (l₁ := [(x,y'),(y',c')]) (l₂ := [(x,y),(y,c)])))))

theorem legLeg_comm : A.legLeg x a a' = A.legLeg x a' a := by
  refine congrArg (A.double x * ·) ((weigh_swap ..).trans ?_)
  exact congrArg (weigh a') (funext fun c' => congrArg (weigh a) (funext fun c =>
    congrArg (nu A.graph) (run_perm A.graph (.swap ..))))

theorem armArm_comm : A.armArm x ψ b ψ' b' = A.armArm x ψ' b' ψ b := by
  refine congrArg (A.double x * ·) ?_
  have hs (f : A.I → A.I → A.I → A.I → ℝ) :
      (weigh ψ fun y => weigh b fun c => weigh ψ' fun y' => weigh b' fun c' => f y c y' c') =
        weigh ψ' fun y' => weigh b' fun c' => weigh ψ fun y => weigh b fun c => f y c y' c' := by
    simp only [weigh_swap b ψ',weigh_swap b b']
    rw [weigh_swap ψ ψ']
    exact congrArg (weigh ψ') (funext fun y' => weigh_swap ..)
  rw [hs]
  exact congrArg (weigh ψ') (funext fun y' => congrArg (weigh b') (funext fun c' =>
    congrArg (weigh ψ) (funext fun y => congrArg (weigh b) (funext fun c => congrArg (nu A.graph)
      (run_perm A.graph (l := [(x,y),(y,c),(x,y'),(y',c')])
        (List.perm_append_comm (l₁ := [(x,y),(y,c)]) (l₂ := [(x,y'),(y',c')])))))))
end Place

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
