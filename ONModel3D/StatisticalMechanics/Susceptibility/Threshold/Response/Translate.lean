module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Regularize

/-! Summing the same finite collection of marked bonds over translates
costs at most its cardinality. The comparison stays on the full free
lattice and works for overlapping translated collections. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm (abs_readCharge_le)

variable {X : Reading} {β b M A : ℝ}

theorem mean_le_aligned (hX : IsTest X) (β : ℝ) : mean X β ≤ X XY.aligned := by
  induction hX with
  | zero => simp [mean]
  | add _ _ ih ij =>
    rw [mean, map_add, ContinuousMap.add_apply]
    exact add_le_add ih ij
  | smul hc _ ih =>
    rw [mean, map_smul, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ih hc
  | cosine p =>
    have he : XY.points Site XY.aligned = 1 := by
      funext x
      exact XY.point_axis
    rw [cosine_apply, he, map_one, show XY.re 1 = 1 by simp [XY.re]]
    exact (le_abs_self _).trans (abs_readCharge_le (XY.freeState β) p)

theorem offset_le (hX : IsTest X) (hM : X XY.aligned ≤ M) (hb : 0 ≤ b)
    (k n : ℕ) (hA : 1 ≤ A * ((2:ℝ)^n)^k) : offset b k n X ≤ (1 + M) * A := by
  have hu := (mean_le_aligned hX b).trans hM
  have hm := (mean_nonneg hX hb).trans hu
  rw [offset, mul_comm k n, pow_mul, div_le_iff₀ (by positivity), mul_assoc]
  exact (add_le_add le_rfl hu).trans (le_mul_of_one_le_right (by positivity) hA)

theorem translate_sum_le (L : Finset LatticeBond)
    (S : Finset Site) {D : ℝ} (hD : ∀ B, raw X β B ≤ D) :
    ∑ x ∈ S, raw X β (L.image (fun e => (x + e.1, e.2))) ≤ L.card * D := by
  let f (e : LatticeBond) := cov (XY.freeState β) X (bondValue 2 e)
  have hx (x : Site) : raw X β (L.image (fun e => (x + e.1, e.2))) =
      ∑ e ∈ L, f (x + e.1, e.2) := by
    refine Finset.sum_image ?_
    intro e _ e' _ h
    exact Prod.ext (add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have he (e : LatticeBond) : ∑ x ∈ S, f (x + e.1, e.2) ≤ D := by
    refine le_trans (le_of_eq ?_) (hD (S.image (fun x => (x + e.1, e.2))))
    exact (Finset.sum_image (f := f) (fun _ _ _ _ h => add_right_cancel (congrArg Prod.fst h))).symm
  simp_rw [hx]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun e _ => he e)).trans_eq (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
