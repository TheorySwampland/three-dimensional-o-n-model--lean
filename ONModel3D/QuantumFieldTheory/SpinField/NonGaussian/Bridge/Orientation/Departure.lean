module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Incidence

/-! Count all departing bond copies at one site, retaining the character
of the residual graph. Conditioning on the direction of the first bond
gives the recursion, with charge balance in the empty graph as base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type} [Fintype I]

/-- Move one positive label from `a` to `x` after deleting its departure. -/
def moved (a : I) (p : Charge I) (x : I) (l : List (I × I)) : ℝ :=
  orient l (p * (evaluation x / evaluation a))

variable [DecidableEq I] (a : I) (p : Charge I) (q : ℤ)

/-- Read the signed exponent of a character at a single site. -/
def AtSite (a : I) (p : Charge I) (q : ℤ) : Prop :=
  ∀ z : Circle, p (Pi.mulSingle a z) = z ^ q

omit [Fintype I] in
theorem AtSite.bond (hp : AtSite a p q) (u v : I) :
    AtSite a (p * (evaluation u / evaluation v)) (q + leg a u - leg a v) := by
  intro z
  change p (Pi.mulSingle a z) * (evaluation u (Pi.mulSingle a z) /
    evaluation v (Pi.mulSingle a z)) = _
  rw [hp z,evaluation_single,evaluation_single,zpow_sub,zpow_add,div_eq_mul_inv,mul_assoc]

omit [Fintype I] in
theorem AtSite.zero (hp : AtSite a p q) (he : p = 1) : q = 0 := by
  by_contra hn
  have hx := hp (Circle.exp (Real.pi / (q : ℝ)))
  rw [he,← Circle.exp_intCast_mul,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)] at hx
  exact Circle.exp_pi_ne_one hx.symm

private theorem move_bond (l : List (I × I)) (u v : I) :
    2 * depart a l (fun x w => moved a p x ((u,v)::w)) =
      depart a l (moved a (p * (evaluation u / evaluation v))) +
        depart a l (moved a (p * (evaluation v / evaluation u))) := by
  apply depart_add
  intro x w
  rw [moved,orient_cons,moved,moved,mul_right_comm p (evaluation x / evaluation a),
    mul_right_comm p (evaluation x / evaluation a)]

private theorem move_incident (l : List (I × I)) (u v : I) :
    (leg a u : ℝ) * moved a p v l =
      (leg a u : ℝ) * orient l (p * (evaluation v / evaluation u)) :=
  (leg_mul a u (fun x => orient l (p * (evaluation v / evaluation x)))).symm

/-- With external exponent `q`, every admissible orientation has exactly
`(degree + q) / 2` departing bond copies. Prescribing one direction in
the normalized orientation sum supplies the cancelling factor one half. -/
theorem departure (l : List (I × I)) (hp : AtSite a p q) :
    (degree a l + (q : ℝ)) * orient l p = depart a l (moved a p) := by
  classical
  induction l generalizing p q with
  | nil =>
    rw [orient_nil,degree,depart]
    split
    · rename_i he
      simp [AtSite.zero a p q hp he]
    · simp
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    have h₁ := ih _ _ (AtSite.bond a p q hp u v)
    have h₂ := ih _ _ (AtSite.bond a p q hp v u)
    push_cast at h₁ h₂
    rw [degree,depart,move_incident a p l u v,move_incident a p l v u]
    linear_combination
      ((degree a l + (leg a u : ℝ) + leg a v + q) / 2) * orient_cons l p u v +
      h₁ / 2 + h₂ / 2 - move_bond a p l u v / 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
