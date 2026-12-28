module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Mixed
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Absolute summability for the rectangular Taylor truncation

The derivative formula for a general multilinear series sums over
permutations. Dividing by both endpoint factorials costs at most
a factor of two per order, so half the original radius suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open scoped ENNReal NNReal

namespace Jet

variable {u v z : Space} {r : ℝ≥0∞} {f : Entries}

private theorem mixed_bound {D : ℝ≥0} {n : ℕ} (w : Fin n → Space) (hw : ∀ i, ‖w i‖ ≤ D)
    {g : Space → ℝ} {p : FormalMultilinearSeries ℝ Space ℝ}
    (hp : HasFPowerSeriesOnBall g p z r) :
    |iteratedFDeriv ℝ n g z w| ≤ (n.factorial : ℝ) * (‖p n‖ * (D:ℝ)^n) := by
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ‖p n‖ * (D:ℝ)^n := by
      apply Finset.sum_le_sum
      intro σ _
      apply ((p n).le_opNorm _).trans
      exact mul_le_mul_of_nonneg_left (by
        simpa using Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => norm_nonneg (w (σ i))) (fun i _ => hw (σ i))) (norm_nonneg _)
    _ = _ := by simp [Fintype.card_perm]

private theorem factor (n m : ℕ) :
    ((n.factorial:ℝ)⁻¹ * (m.factorial:ℝ)⁻¹) * ((n+m).factorial:ℝ) ≤ (2 : ℝ)^(n+m) := by
  have he : ((n+m).factorial:ℝ) =
      ((n+m).choose m:ℝ) * (n.factorial:ℝ) * (m.factorial:ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n m).symm
  rw [he]
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  have hm : (m.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  exact_mod_cast Nat.choose_le_two_pow (n+m) m

theorem System.summable (h : System f u v) (hz : z ≠ 0) (hs : Series (f 0 0) z r)
    {D : ℝ≥0} (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D) (hr : (↑(2*D) : ℝ≥0∞) < r) :
    Summable (fun ij : ℕ × ℕ => (ij.1.factorial : ℝ)⁻¹ *
      ((ij.2.factorial : ℝ)⁻¹ * f ij.1 ij.2 z)) := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨a,ha,C,_,hc⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius (hr.trans_le hp.r_le)
  have hg := summable_geometric_of_lt_one ha.1.le ha.2
  refine ((hg.mul_of_nonneg hg (fun _ => pow_nonneg ha.1.le _)
    (fun _ => pow_nonneg ha.1.le _)).mul_left C).of_norm_bounded ?_
  rintro ⟨n,m⟩
  obtain ⟨w,hw,he⟩ := h.mixed n m hu hv
  simp only [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
  rw [← he z hz, ← mul_assoc, ← pow_add]
  calc
    _ ≤ ((n.factorial:ℝ)⁻¹ * (m.factorial:ℝ)⁻¹) *
        (((n+m).factorial:ℝ) * (‖p (n+m)‖ * (D:ℝ)^(n+m))) :=
      mul_le_mul_of_nonneg_left (mixed_bound w hw hp) (by positivity)
    _ ≤ (2:ℝ)^(n+m) * (‖p (n+m)‖ * (D:ℝ)^(n+m)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (factor _ _) (by positivity)
    _ = ‖p (n+m)‖ * ((↑(2*D):ℝ)^(n+m)) := by push_cast; rw [mul_pow]; ring
    _ ≤ _ := hc (n+m)

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
