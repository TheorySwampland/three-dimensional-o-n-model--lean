module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Subtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Spend a single geometric allowance for the difference of the two restored terminal errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near

open Filter Finset PowerSeries WordJet
open Lag (observed Terminal)
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] {S : System Ω κ}
    {i k n : ℕ} {B R F A Z ρ U : ℝ} {X G O O' : Ω → Direction}

theorem all_coefficients (hρ : 0 ≤ ρ)
    (h : Terminal S B R O X n k ρ F A Z 0) (ha : A ≤ U) (hz : Z ≤ U)
    (hi : i < n) (b : κ) (o : ℕ) (ho : o ≤ k) :
    |coeff o (S.term B O i n b)| ≤ U * ρ^(n-i) := by
  rcases (Nat.eq_zero_or_pos o) with rfl|h'
  · exact (h.constant i hi b).trans ((add_zero ..).trans_le
      (mul_le_mul_of_nonneg_right hz (pow_nonneg hρ _)))
  exact (h.positive i hi b o h' ho).trans (mul_le_mul_of_nonneg_right ha (pow_nonneg hρ _))

theorem geometric (hρ : 0 ≤ ρ)
    (h : Terminal S B R (G-O) X n k ρ (F*ρ^n) A Z 0)
    (h' : Terminal S B R (G-O') X n k ρ (F*ρ^n) A Z 0)
    (hf : F ≤ U) (ha : A ≤ U) (hz : Z ≤ U) :
    |coeff k (observed S B R (O-O') (S.transfer 0 n X) n)| ≤ (U+U)*ρ^n ∧
    ∀ i < n, ∀ b o, o ≤ k → |coeff o (S.term B (O-O') i n b)| ≤ (U+U)*ρ^(n-i) := by
  have he : O-O' = (G-O')-(G-O) := by abel
  rw [he,Lag.observed_sub,map_sub]
  refine ⟨(abs_sub ..).trans ((add_le_add h'.start h.start).trans ?_),?_⟩
  · rw [add_mul]
    have hx := mul_le_mul_of_nonneg_right hf (pow_nonneg hρ n)
    exact add_le_add hx hx
  intro i hi b o ho
  rw [term_sub,map_sub,add_mul]
  exact (abs_sub ..).trans (add_le_add (all_coefficients hρ h' ha hz hi b o ho)
    (all_coefficients hρ h ha hz hi b o ho))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near
end
