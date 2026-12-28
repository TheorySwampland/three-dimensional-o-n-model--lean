module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Unit

/-! Only the ratio of the two measured transverse covariances
enters the change of normalization. The factor from the initial
prediction contains one additional power of the inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Filter MeasureTheory Critical
open NonGaussian (betaChi)
open Prediction (Probe Approx normalized normalized_bounded normalized_local)
open Stress.Fixed (prediction IsBoundedObservable gibbsAverage)
open Stress.Fixed.Construction
open Stress.Fixed.Shell (mirror Transfers)
open Stress.Fixed.Construction.Trim (clip bounded_clip clip_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t r n : ℕ}
  {X Y Z : Probe} {C D ε η : ℝ}

open Stress.Fixed (prediction_smul prediction_nonneg)
variable {A B H a : ℝ}

theorem rescale (hν : IsFreeBoundaryState betaChi ν)
    (h : Approx (normalized ν t) r η D) (hd : 0 ≤ D)
    (hb : Unit.p ν t / Unit.p ν n ≤ B)
    (he : Unit.p ν t / Unit.p ν n * η ≤ ε) :
    Approx (normalized ν n) r ε (B * D) := by
  let q := Unit.p ν t / Unit.p ν n
  have hq : 0 < q := div_pos (Unit.p_pos hν _) (Unit.p_pos hν _)
  have hu : normalized ν n = q • normalized ν t := by
    funext σ
    simp only [q, normalized, Pi.smul_apply, smul_eq_mul,
      div_mul_eq_mul_div, mul_div_cancel₀ _ (Unit.p_pos hν t).ne']
  obtain ⟨G,hg,hs,hg',ha⟩ := h
  refine ⟨q • G,measurable_const.mul hg, fun _ _ h => congrArg (q * ·) (hs h),?_,?_⟩
  · intro σ
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left (hg' σ) hq.le |>.trans (mul_le_mul_of_nonneg_right hb hd)
  · rw [hu,← smul_sub,prediction_smul, abs_of_pos hq]
    exact (mul_le_mul_of_nonneg_left ha hq.le).trans he

theorem transfer_cost (hν : IsFreeBoundaryState betaChi ν)
    (ht : 0 < t) (hn : t ≤ n) (hC : 0 < C) (hH : 0 < H)
    (hD : 0 < A) (hη : 0 ≤ η) (h : prediction (normalized ν t) t ≤ H)
    (hsmall : (t : ℝ) / n ≤ a)
    (hc : (t : ℝ)^3 * Unit.p ν t ≤ A * ((n : ℝ)^3 * Unit.p ν n))
    (hb : Unit.p ν t / Unit.p ν n ≤ B) :
    Unit.p ν t / Unit.p ν n *
      (C * (((t : ℝ) / n)^4 * prediction (normalized ν t) t + η)) ≤
      C * H * A * a + B * C * η := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (ht.trans_le hn)
  have hq : 0 < Unit.p ν n := Unit.p_pos hν n
  have hq' : 0 < Unit.p ν t / Unit.p ν n := div_pos (Unit.p_pos hν _) hq
  have hh : ((t : ℝ) / n) ^ 3 * (Unit.p ν t / Unit.p ν n) ≤ A := by
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
    exact hc
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h hC.le) hh (by positivity)
      (by positivity)) hsmall (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hC.le) hη))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
