module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Retain
import Mathlib.Tactic.Positivity

/-! Separate the exact fine discrepancy from the bounded cost of discarded records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] {R' R L' L l : ℕ} {J : Joint Ω Θ U V R' R}
    {B H : ℝ} {t : Θ} {x w : Ω}

theorem contrast_bound (J : Joint Ω Θ U V R' R) (L : ℕ) (hB : 0 ≤ B) (t : Θ) (x w : Ω) :
    J.contrast L B t x w ≤ (box (3*R+2*L)).card * (2*B) := by
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  intro i _
  rw [two_mul,sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (trim_bound hB _))
    ((neg_le_abs _).trans (trim_bound hB _))

variable [Fintype V] [Nonempty U] [MeasurableSpace U]
    {T : Θ → Pairing V Ω R} {ξ : Word V (8*R) → Word V (8*R) → ℝ} {D : ℝ}
    {p : Letters U} {F : ∀ s, Word U s → ℝ}

theorem balance (hs : J.violations T ξ p D L' L l B t x w < 1) (F : ∀ s, Word U s → ℝ) :
    J.contrast L B t x w - J.adjusted p F L' L t x w =
      defect p F L' (3*R'+2*L') (J.X x) (J.X w) := by
  have he : J.contrast L B t x w =
      ∑ i ∈ box (3*R+2*L), (J.A t i x - J.A t i w) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hx,hw⟩ := uncut hs hi
    rw [trim_eq hx,trim_eq hw]
  rw [he,adjusted,sub_sub_cancel]

/-- On the retained part, the only remaining error is the true fine
defect. Elsewhere just use the clipping level and the log bound. -/
theorem split_cost (T : Θ → Pairing V Ω R) (ξ : Word V (8*R) → Word V (8*R) → ℝ)
    (D : ℝ) (l : ℕ) (hB : 0 ≤ B) (h : |J.adjusted p F L' L t x w| ≤ H) :
    max 0 (J.contrast L B t x w - J.adjusted p F L' L t x w) ≤
    max 0 (defect p F L' (3*R'+2*L') (J.X x) (J.X w)) * J.keep T ξ p D L' L l B t x w +
    ((box (3*R+2*L)).card * (2*B)+H) * J.violations T ξ p D L' L l B t x w := by
  have hH := (abs_nonneg _).trans h
  have hK : 0 ≤ ((box (3*R+2*L)).card:ℝ) * (2*B) + H := by positivity
  by_cases hs : J.violations T ξ p D L' L l B t x w < 1
  · rw [balance hs F,keep,ite_eq_left hs,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hK violations_nonneg)
  rw [keep,ite_eq_right hs,mul_zero,zero_add]
  refine le_trans ?_ (le_mul_of_one_le_right hK (le_of_not_gt hs))
  rw [sub_eq_add_neg]
  exact max_le hK (add_le_add (J.contrast_bound L hB t x w) ((neg_le_abs _).trans h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint
end
