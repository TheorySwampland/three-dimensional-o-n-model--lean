module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Reading
import Mathlib.Tactic.Linarith

/-! Compact approximation of positive source densities, removing a
single prescribed point before any conformal transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {μ : FieldLaw 2} {c Δ : ℝ} {p : Point 2 → ℝ}

def trim (p : Point 2 → ℝ) (a : Point 2) (n : ℕ) (x : Point 2) :=
  p x * smoothTransition ((n:ℝ)+1-radius x^2) *
    smoothTransition ((n:ℝ)*radius (x-a)^2-1)

theorem trim_smooth (hp : ContDiff ℝ ∞ p) (a : Point 2) (n : ℕ) :
    ContDiff ℝ ∞ (trim p a n) := by
  have ht : ContDiff ℝ ∞ (fun x => radius (x-a) ^ 2) :=
    smooth_radius.comp (contDiff_id.sub contDiff_const)
  exact (hp.mul (smoothTransition.contDiff.comp (contDiff_const.sub smooth_radius))).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul ht).sub contDiff_const))

theorem trim_compact (p : Point 2 → ℝ) (a : Point 2) (n : ℕ) : HasCompactSupport (trim p a n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (n+1 : ℝ)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hx ?_)
  have hh := sq_nonneg (radius x - 1)
  rw [trim, smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul]

theorem trim_off (p : Point 2 → ℝ) (a : Point 2) (n : ℕ) : a ∉ tsupport (trim p a n) := by
  have he : tsupport (trim p a n) ⊆ {x : Point 2 | 1 ≤ (n:ℝ)*radius (x-a)^2} := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_le continuous_const (continuous_const.mul
        ((Collision.radius_continuous.comp (continuous_id.sub continuous_const)).pow 2)))
    change 1 ≤ (n:ℝ)*radius (x-a)^2
    exact le_of_not_gt fun h => hx (show trim p a n x = 0 by
      rw [trim, smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr (show (n:ℝ)*radius (x-a)^2 ≤ 1 from h.le)), mul_zero])
  intro h
  have hu := he h
  norm_num [radius] at hu

theorem trim_eventual (p : Point 2 → ℝ) {a x : Point 2} (hx : x ≠ a) :
    ∀ᶠ n in atTop, trim p a n x = p x := by
  have hd := sq_pos_of_pos (Collision.radius_pos (sub_ne_zero.mpr hx))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (radius x ^ 2),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually_ge_atTop 2] with n ha hb
  rw [trim,smoothTransition.one_of_one_le (by linarith only [ha]),
    smoothTransition.one_of_one_le (by linarith only [hb]),mul_one,mul_one]

def punctured (hp : ContDiff ℝ ∞ p) (a : Point 2) (n : ℕ) : RealTest :=
  (trim_compact p a n).toSchwartzMap (trim_smooth hp a n)

theorem trim_bounds (hp : Below Δ p) (a : Point 2) (n : ℕ) (x : Point 2) :
    trim p a n x ∈ Icc 0 (weight (3-Δ) x) := by
  have hv := hp.range x
  unfold trim
  exact ⟨mul_nonneg (mul_nonneg hv.1 (smoothTransition.nonneg _)) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (mul_nonneg hv.1 (smoothTransition.nonneg _))
      (smoothTransition.le_one _)).trans
      ((mul_le_of_le_one_right hv.1 (smoothTransition.le_one _)).trans hv.2)⟩

theorem approaches (hp : ContDiff ℝ ∞ p) (hb : Below Δ p) (a : Point 2) :
    Approaches Δ p (punctured hp a) := by
  refine ⟨fun n => ⟨(punctured hp a n).continuous.measurable,trim_bounds hb a n⟩,?_⟩
  have h : ∀ᵐ x : Point 2, x ≠ a := by simp [ae_iff]
  filter_upwards [h] with x hx
  exact tendsto_const_nhds.congr' ((trim_eventual p hx).mono fun _ he => he.symm)

def window (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hp : ContDiff ℝ ∞ p) : Lp ℝ 2 μ.toMeasure :=
  limUnder atTop (fun n => valued hu (punctured hp 0 n))

theorem reads_window (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hp : ContDiff ℝ ∞ p) (hb : Below Δ p) :
    Reads hu p (window hu hp) :=
  let h := approaches hp hb 0
  ⟨_, h, h.converges hu hΔ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
