module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

/-! Pinning selected vertices and reversing some of the other spins
can only add terms to a positive directed-current partition function.
This comparison is for the unnormalized partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold

open StatisticalMechanics PhaseDiagram XY XY.Current
open Imaginary (total)

variable {V E : Type} [Fintype V] [Fintype E]

theorem total_comp_le (q q' : E → XY.Charge V) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (b : E → ℝ) (F : (V → Circle) → V → Circle)
    (hc : ∀ e z, q' e z = q e (F z)) :
    total q A b 1 ≤ total q' A b 1 := by
  refine hasSum_le (fun m => ?_) (hasSum_sector _ _ _) (hasSum_sector _ _ _)
  by_cases h : 1 * monomial (direction q) m = 1
  · have h' : 1 * monomial (direction q') m = 1 := by
      rw [one_mul] at h ⊢
      ext z
      have he : monomial (direction q') m z = monomial (direction q) m (F z) := by
        rw [monomial_apply,monomial_apply]
        refine Finset.prod_congr rfl fun d _ => congrArg (· ^ m d) ?_
        unfold direction
        split
        · exact hc _ z
        · exact congrArg Inv.inv (hc _ z)
      rw [h] at he
      exact congrArg (fun x : Circle => (x : ℂ)) he
    simp only [sector,ite_eq_left h,ite_eq_left h',le_refl]
  · rw [sector,ite_eq_right h]
    exact sector_nonneg (direction q') (A := FixedCenter.Five.Angular.rate A b)
      (fun d => mul_nonneg (div_nonneg (hA d.1) zero_le_two)
        (Real.exp_pos _).le) _ _

/-- A missing spin is fixed at angle zero. A true flag reverses the
angle on the corresponding free component. -/
def point (s : V → Option Bool) (x : V) : XY.Charge V :=
  match s x with
  | none => 1
  | some false => evaluation x
  | some true => (evaluation x)⁻¹

variable (G : NonGaussian.Bridge.Graph V E) (s : V → Option Bool)

def reduced (e : E) : XY.Charge V := point s (G.left e) / point s (G.right e)

theorem pin_le (b : E → ℝ) :
    total G.charge G.coupling b 1 ≤ total (reduced G s) G.coupling b 1 :=
  total_comp_le _ _ G.nonneg b (fun z x => point s x z) fun _ _ => rfl

/-- Assumptions on each bond of a folded profile. The phase change
on a bond touching a pin is zero. -/
structure Compatible (b : E → ℝ) (φ : V → ℝ) : Prop where
  pin : ∀ e, s (G.left e) = none ∨ s (G.right e) = none → b e = 0
  free : ∀ e i j, s (G.left e) = some i → s (G.right e) = some j →
    i = j ∧ b e = if i then -(φ (G.right e) - φ (G.left e)) else φ (G.right e) - φ (G.left e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Fold
end
