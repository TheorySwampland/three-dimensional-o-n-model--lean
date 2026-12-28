module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Midpoint
import MaximalCorrelation.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face.Reflection

/-! Reflect the actual predictor on the finite observed set in a
coordinate plane halfway to the signal. The maximal correlation
bound applies to the predictor and its reflected copy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small

open Critical Critical.Drop MeasureTheory ProbabilityTheory
open StatisticalMechanics.CenterPlane StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Face
open QFTInfra.LatticeMaximalCorrelation (Normal long_equal_radius IsLocalL2
  exists_dist_eq_coord axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x z : Site} {S : Finset Site}
  {d r : ℕ}

private theorem signal_cov (h : Regular ν) (i : Fin 2) (x y : Site) :
    covariance (signal i x) (signal i y) ν.toMeasure = spinTwoPoint ν (y-x) / 2 := by
  rw [covariance_eq_sub (signal_memLp ν i x) (signal_memLp ν i y),
    signal_mean h.symmetric,zero_mul,sub_zero]
  simpa only [Pi.mul_apply,signal,show ((2 : ℕ+) : ℝ) = 2 by norm_num] using
    h.symmetric.coordinate_pair h.reflection.stationary i x y

private theorem signal_reflected (h : Regular ν) (i : Fin 2) (k : Fin 3)
    (hd : (d : ℤ) ≤ |z k - x k|) :
    (Normal.axis k).reflectedCov ν.toMeasure (z k + x k) (signal i x) ≤ axial ν d / 2 := by
  change covariance (signal i x) (signal i ((Normal.axis k).mirror (z k + x k) x))
    ν.toMeasure ≤ _
  rw [signal_cov h]
  refine div_le_div_of_nonneg_right ((h.le_axial _ k).trans (h.axial_antitone ?_)) zero_le_two
  rw [Pi.sub_apply,Normal.axis_mirror,axisReflection,Function.update_self,add_sub_cancel_right]
  rw [Int.abs_eq_natAbs] at hd
  omega

theorem overlap_le (h : Regular ν) (i : Fin 2)
    (hs : ∀ y ∈ S, y - z ∈ box r) (hr : 1 ≤ r) (hrd : 2 * r ≤ d)
    (hx : (d : ℝ) ≤ ‖x-z‖) :
    overlap ν S i x x ≤ 300 * (r : ℝ) / d * axial ν d := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← dist_eq_norm,dist_comm] at hx
  obtain ⟨k,hk⟩ := exists_dist_eq_coord z x
  have hm : (d : ℤ) ≤ |z k - x k| := by rw [hk] at hx; exact_mod_cast hx
  let n := Normal.axis k
  let t := z k + x k
  have he : dist z (n.mirror t z) = dist z x := by
    rw [n.dist_mirror,hk,show n.ht z = 2*z k from rfl]
    unfold t
    rw [Int.cast_add,Int.cast_mul,Int.cast_two]
    exact congrArg abs (by ring : (z k : ℝ) + x k - 2*z k = -(z k - (x k : ℝ))) |>.trans
      (abs_neg _)
  let F := prediction ν S i x
  have hf : IsLocalL2 ν.toMeasure (Metric.closedBall z r) F := by
    have hi : IsLocalL2 ν.toMeasure (S : Set Site) F :=
      ⟨(prediction_measurable ν S i x).mono (observed_le _ _) le_rfl,
        prediction_memLp ν S i x,prediction_depends ν S i x⟩
    exact hi.mono fun y hy => Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; exact mem_box_norm.mp (hs y hy))
  have hg : IsLocalL2 ν.toMeasure (Metric.closedBall x r) (signal i x) := by
    have hi : IsLocalL2 ν.toMeasure {x} (signal i x) :=
      ⟨(continuous_signal i x).measurable,signal_memLp ν i x,
        fun _ _ h => congrArg (fun s : Spin 2 => s.val i) (h x rfl)⟩
    exact hi.mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity)))
  have hu := long_equal_radius.image_le h.reflection (n.mirror_preserving h.reflection t)
    (n.mirror_isometry t) ((hd.trans_le hx).trans_eq he.symm) hf
  have hv : variance F ν.toMeasure ≤ overlap ν S i x x := by
    rw [overlap_self]
    exact variance_le_expectation_sq hf.memLp.aestronglyMeasurable
  have hc : covariance F (signal i x) ν.toMeasure = overlap ν S i x x := by
    rw [covariance_eq_sub hf.memLp hg.memLp,signal_mean h.symmetric,mul_zero,sub_zero,
      overlap_eq]
    rfl
  have hlow : 0 ≤ (n.reflectedCov ν.toMeasure t (signal i x)) := by
    change 0 ≤ covariance (signal i x) (signal i (n.mirror t x)) ν.toMeasure
    rw [signal_cov h]
    exact div_nonneg (h.nonneg _) zero_le_two
  have hpred : n.reflectedCov ν.toMeasure t F ≤
      300 * (2*(r : ℝ)) / d * overlap ν S i x x := by
    refine (le_abs_self _).trans (hu.trans ?_)
    rw [he]
    refine mul_le_mul (div_le_div₀ (by positivity) ?_ hd hx) hv (variance_nonneg _ _)
      (by positivity)
    have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hopen := overlap_self_nonneg ν S i x
  have hl := NonGaussian.Harmonic.Prediction.midpoint_sq h.reflection hf hg k
    (show (2:ℤ)*r ≤ |z k - x k| from (by exact_mod_cast hrd : (2:ℤ)*r ≤ d).trans hm)
  rw [hc] at hl
  have hb := hl.trans (mul_le_mul hpred (signal_reflected h i k hm) hlow (by positivity))
  rcases hopen.eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg (by positivity) (h.axial_nonneg _)
  apply le_of_mul_le_mul_right _ hz
  exact (sq _).symm.le.trans (hb.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Small
