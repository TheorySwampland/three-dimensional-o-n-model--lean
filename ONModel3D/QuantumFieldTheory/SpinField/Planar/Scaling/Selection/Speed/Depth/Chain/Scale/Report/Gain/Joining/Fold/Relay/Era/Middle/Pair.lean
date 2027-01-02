module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Guard

/-! Test the centered exterior difference only against the entire transferred row and the constant function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite


open Real (exp log)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {k : ℕ} {σ H E K : ℝ}



variable {O₀ O₁ : (↥V → A) → Direction} {U : Set Site} {M : ℝ}

def Agrees (Q : Model (↥V → A)) (k : ℕ) (U : Set Site) (H E : ℝ)
    (O O' : (↥V → A) → Direction) : Prop :=
  ∀ Y, Guard k 1 U Y H → testNorm k 1 (Q.law (O*Y) - Q.law (O'*Y)) ≤ E

theorem Agrees.trans {E' : ℝ} {Q : Model (↥V → A)}
    (h : Agrees Q k U H E O O₀) (h' : Agrees Q k U H E' O₀ O₁) :
    Agrees Q k U H (E+E') O O₁ := by
  intro Y hY
  rw [← sub_add_sub_cancel (Q.law (O*Y)) (Q.law (O₀*Y))]
  exact (map_add_le_add ..).trans (add_le_add (h Y hY) (h' Y hY))

theorem Agrees.centered {Q : Model (↥V → A)} (h : Agrees Q k U H E O O₀)
    (hH : 1 ≤ H) (hX : Guard k 1 U X H) (hc : testNorm k 1 (Q.law X) ≤ M) :
    testNorm k 1 (Q.law (remove Q O*X) - Q.law (remove Q O₀*X)) ≤ E + E*M := by
  have h₁ := h 1 ((Guard.one k 1 U).mono (Set.Subset.refl _) hH)
  rw [mul_one,mul_one] at h₁
  rw [subtract,subtract,sub_sub_sub_comm,← sub_mul]
  exact (map_sub_le_add ..).trans (add_le_add (h X hX)
    ((map_mul_le_mul ..).trans (mul_le_mul h₁ hc (apply_nonneg ..) ((apply_nonneg ..).trans h₁))))

variable {Q : Model (↥V → A)}
theorem clipped (h : ∀ Y, BoundedJet (Truncate.baseline Q) k 4 H Y →
    testNorm k 1 (Q.law (O₀*Y) - Q.law (O*Y)) ≤ E) :
    Agrees Q k U H E O O₀ := by
  intro Y hy
  rw [← neg_sub, map_neg_eq_map]
  exact h Y (fourth Q hy.nonneg hy.bound)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
