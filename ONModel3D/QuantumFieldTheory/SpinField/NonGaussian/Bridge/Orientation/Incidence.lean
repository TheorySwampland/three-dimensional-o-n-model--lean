module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Basic

/-! Mark a departing half-edge and delete its own copy of the bond.
This realizes a single local pairing from `switch/identity.md` (2).
No choice of an ordering on sites or on repeated edges is necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type} [DecidableEq I]

/-- Contribution of one labelled leg at `x` to the degree at `a`. -/
def leg (a x : I) : ℤ := if x = a then 1 else 0

theorem leg_nonneg (a x : I) : 0 ≤ (leg a x : ℝ) := by
  unfold leg
  split <;> simp

theorem leg_mul (a x : I) (f : I → ℝ) : (leg a x : ℝ) * f x = (leg a x : ℝ) * f a := by
  by_cases h : x = a <;> simp [leg,h]

theorem evaluation_single (a x : I) (z : Circle) :
    evaluation x (Pi.mulSingle a z) = z ^ leg a x := by
  change (Pi.mulSingle a z : I → Circle) x = _
  by_cases h : x = a
  · simp [leg,h]
  · rw [Pi.mulSingle_eq_of_ne h,leg,ite_eq_right h,zpow_zero]

/-- Degree from internal bond copies only. -/
def degree (a : I) : List (I × I) → ℝ
  | [] => 0
  | (u,v)::l => degree a l + leg a u + leg a v

theorem degree_nonneg (a : I) (l : List (I × I)) : 0 ≤ degree a l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih => exact add_nonneg (add_nonneg ih (leg_nonneg a e.1)) (leg_nonneg a e.2)

/-- Sum a continuation over all incident half-edges. Its arguments are
the other vertex and the remaining list, in its original order. -/
def depart (a : I) : List (I × I) → (I → List (I × I) → ℝ) → ℝ
  | [],_ => 0
  | (u,v)::l,f =>
    leg a u * f v l + leg a v * f u l + depart a l (fun x w => f x ((u,v)::w))

variable {f g h : I → List (I × I) → ℝ}

theorem depart_add (a : I) (l : List (I × I)) (hf : ∀ x w, 2 * f x w = g x w + h x w) :
    2 * depart a l f = depart a l g + depart a l h := by
  induction l generalizing f g h with
  | nil => simp [depart]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    specialize ih (f := fun x w => f x ((u,v)::w)) (g := fun x w => g x ((u,v)::w))
      (h := fun x w => h x ((u,v)::w)) fun x w => hf _ _
    simp only [depart]
    linear_combination (leg a u : ℝ) * hf v l + (leg a v : ℝ) * hf u l + ih

theorem depart_le (a : I) (l : List (I × I))
    (hf : ∀ x w, w.length < l.length → f x w ≤ g x w + h x w) :
    depart a l f ≤ depart a l g + depart a l h := by
  induction l generalizing f g h with
  | nil => simp [depart]
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    specialize ih (f := fun x w => f x ((u,v)::w)) (g := fun x w => g x ((u,v)::w))
      (h := fun x w => h x ((u,v)::w)) fun x w hw => hf _ _ (Nat.succ_lt_succ hw)
    have hv := mul_le_mul_of_nonneg_left (hf v l (Nat.lt_succ_self _)) (leg_nonneg a u)
    have hu := mul_le_mul_of_nonneg_left (hf u l (Nat.lt_succ_self _)) (leg_nonneg a v)
    simp only [depart]
    linarith only [hv,hu,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
