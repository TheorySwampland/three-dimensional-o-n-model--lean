module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Cluster.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ClusterLimit

/-! Remove bounded test cutoffs using integrability of the limiting mixed words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
namespace Cluster

open Critical OrderedPhase Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open NonGaussian (betaChi)
open NonGaussian.Charge.Truncation
open scoped BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : FieldLaw 1}
  {s q : ℕ → ℕ} {n m : ℕ} {L : ℝ} {u : Point 2}

def clipped (n r : ℕ) : (Fin n → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => clip r (∏ i, y i))
    ((continuous_clip r).comp (continuous_finsetProd _ fun i _ => continuous_apply i))
    r (fun _ => by rw [Real.norm_eq_abs]; exact abs_clip (Nat.cast_nonneg _) _)

private theorem clip_le (r : ℕ) (f : Fin n → SpinTest 1) (ω : SpinField.Field 1) :
    |clipped n r (evaluate f ω)| ≤ |∏ i, ω (f i)| :=
  abs_clip_le (Nat.cast_nonneg r) _

private theorem clip_limit (f : Fin n → SpinTest 1) (ω : SpinField.Field 1) :
    Tendsto (fun r => clipped n r (evaluate f ω)) atTop (𝓝 (∏ i, ω (f i))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |∏ i, ω (f i)|)]
    with r hr
  exact (clip_eq hr).symm

theorem clip_integral (h : Wick.MomentData P) (f : Fin n → SpinTest 1) :
    Tendsto (fun r => ∫ ω, clipped n r (evaluate f ω) ∂P.toMeasure)
      atTop (𝓝 (mixedMoment P f)) := by
  exact tendsto_integral_of_dominated_convergence (fun ω : SpinField.Field 1 => |∏ i, ω (f i)|)
    (fun r => ((clipped n r).continuous.comp (continuous_evaluate f)).aestronglyMeasurable)
    (h.integrable _ f).abs (fun r => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact clip_le r f ω)
    (ae_of_all _ (clip_limit f))

theorem clip_integral_pair (h : Wick.MomentData P)
    (f : Fin n → SpinTest 1) (g : Fin m → SpinTest 1) :
    Tendsto (fun r => ∫ ω, clipped n r (evaluate f ω) * clipped m r (evaluate g ω) ∂P.toMeasure)
      atTop (𝓝 (mixedMoment P (Fin.append f g))) := by
  have hi : Integrable (fun ω : SpinField.Field 1 => (∏ i, ω (f i)) * ∏ i, ω (g i))
      P.toMeasure := by
    simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] using
      h.integrable _ (Fin.append f g)
  simp only [mixedMoment, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  refine tendsto_integral_of_dominated_convergence
    (fun ω : SpinField.Field 1 => |(∏ i, ω (f i)) * ∏ i, ω (g i)|)
    (fun r => (((clipped n r).continuous.comp (continuous_evaluate f)).mul
      ((clipped m r).continuous.comp (continuous_evaluate g))).aestronglyMeasurable)
    hi.abs (fun r => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => (clip_limit f ω).mul (clip_limit g ω))
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (clip_le r f ω) (clip_le r g ω) (abs_nonneg _) (abs_nonneg _)

/-- The translated second moment equals the unshifted one by stationarity
of the limiting moment family. -/
theorem mixed_bound (h : Limit ν s q P) (hν : IsFreeBoundaryState betaChi ν)
    (hs : ∀ k, 1 ≤ s k) (hq : Tendsto q atTop atTop)
    (f : Fin n → SpinTest 1) (g : Fin m → SpinTest 1)
    (hL : 0 ≤ L) (hf : ∀ i y, f i y ≠ 0 → ‖y‖ ≤ L)
    (hg : ∀ i y, g i y ≠ 0 → ‖y‖ ≤ L) (hu : 8 * (L + 1 + 3) ≤ ‖u‖) :
    |mixedMoment P (Fin.append f (fun j => spatialShift (-u) (g j))) -
      mixedMoment P f * mixedMoment P g| ≤ 600 * (L + 1 + 3) / ‖u‖ *
      Real.sqrt (mixedMoment P (Fin.append f f) * mixedMoment P (Fin.append g g)) := by
  let g' := fun j => spatialShift (-u) (g j)
  have hl := ((clip_integral_pair h.moment f g').sub
    ((clip_integral h.moment f).mul (clip_integral h.moment g'))).abs
  have hr := ((clip_integral_pair h.moment f f).mul
    (clip_integral_pair h.moment g' g')).sqrt.const_mul (600 * (L + 1 + 3) / ‖u‖)
  have he := le_of_tendsto_of_tendsto' hl hr
    (fun r => bound h hν hs hq f g hL hf hg hu (clipped n r) (clipped m r))
  unfold g' at he
  rwa [spatialShift_append, h.moment.stationary, h.moment.stationary] at he

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
