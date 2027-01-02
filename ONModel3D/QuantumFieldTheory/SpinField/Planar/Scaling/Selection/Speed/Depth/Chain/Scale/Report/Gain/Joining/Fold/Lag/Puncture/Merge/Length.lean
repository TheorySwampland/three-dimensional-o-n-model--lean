module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Length
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Keep the number of untouched magnetic legs on the logarithmic window scale. Set the positive-order loss after choosing the comparison depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Filter Finset WordJet PowerSeries
open Real (exp)
open scoped Classical Topology

variable {j k P M : ℕ} {α ε H δ E : ℝ}

open Network
open Meet (window depth PositiveScale)
open Magnetic.Word.Geometry (Ready)

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ} {B D n : ℕ}
    {w : ℕ → ℝ} {l : Filter ℕ} {A u : ℝ}

theorem weight (hw : 0 ≤ u) (hD : 1 ≤ D) (hj : (j:ℝ) ≤ (D+1:ℝ)*u)
    (hA : 1 ≤ A) (hn : (n:ℝ) ≤ H*u) :
    exp (8*(D:ℝ)⁻¹*j)*A^n * exp ((D:ℝ)⁻¹*j) ≤ exp ((18+H*Real.log A)*u) := by
  have hD' : (1:ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have h₀ : (D:ℝ)⁻¹*j ≤ 2*u := by
    rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hD')]
    refine hj.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hD']) hw
  have he : A^n = exp ((n:ℝ)*Real.log A) := by
    rw [Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans_le hA)]
  rw [he,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [h₀,mul_le_mul_of_nonneg_right hn (Real.log_nonneg hA)]

theorem lengths (hw : PositiveScale l w) (F : Flow.Frame κ) (hε : 0 < ε)
    (hA : 1 ≤ A) (B : ℕ) :
    ∃ E ≥ (1:ℝ), ∀ D : ℕ, 1 ≤ D → ∀ᶠ s in l,
      let j := depth w D s
      ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ u, Ready ε t j u →
      ∀ n : ℕ, n ≤ u.card →
        exp (8*(D:ℝ)⁻¹*j)*A^n * exp ((D:ℝ)⁻¹*j) ≤ exp (E*window w s) := by
  obtain ⟨L,hL,h⟩ := Magnetic.Word.Geometry.length hε F
  have hl := zero_le_one.trans hL
  have hlog := Real.log_nonneg hA
  refine ⟨18+L*B*Real.log A,?_,fun D hD => ?_⟩
  · exact (by norm_num : (1:ℝ) ≤ 18).trans (le_add_of_nonneg_right (by positivity))
  filter_upwards [hw.large,hw.upper_depth D] with s hs hj
  intro j t ht u hu n hn
  refine weight (zero_le_one.trans hs) hD hj hA ?_
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hn).trans
    ((h t j u hu).trans (mul_le_mul_of_nonneg_left ht hl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
