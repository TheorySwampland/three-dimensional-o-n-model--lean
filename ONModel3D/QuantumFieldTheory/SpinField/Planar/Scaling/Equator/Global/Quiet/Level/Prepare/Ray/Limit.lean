module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! Dominated convergence of plane windows in the planar energy gives
convergence in mean square of the associated time-zero readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.RayReading

open Critical Filter MeasureTheory Set
open Critical.Rotation (Plane)
open Rigid.Special.Axis.Transfer (plane_ae_ne)
open scoped Topology ENNReal

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {c Δ A : ℝ}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

private theorem flat_zero (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    {f : ι → Plane → ℝ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i p, |f i p| ≤ A * base (3-Δ) p) (hl : ∀ p, Tendsto (fun i => f i p) l (𝓝 0)) :
    Tendsto (fun i => flat (2*Δ) (f i)) l (𝓝 0) := by
  let G (g : Plane → ℝ) (p : Plane × Plane) :=
    ‖p.1-p.2‖ₑ ^ (-(2*Δ)) * (‖g p.1‖ₑ * ‖g p.2‖ₑ)
  have hg {g : Plane → ℝ} (h : Measurable g) : Measurable (G g) := by
    unfold G
    exact (by fun_prop : Measurable fun p : Plane × Plane => ‖p.1-p.2‖ₑ ^ (-(2*Δ))).mul
      ((h.comp measurable_fst).eNorm.mul (h.comp measurable_snd).eNorm)
  have he {g : Plane → ℝ} (h : Measurable g) : flat (2*Δ) g = ∫⁻ p, G g p := by
    rw [Measure.volume_eq_prod]
    exact (lintegral_prod _ (hg h).aemeasurable).symm
  let D := fun p => A * base (3-Δ) p
  have hd : Measurable D := measurable_const.mul (base_measurable _)
  have hD : (∫⁻ p, G D p) ≠ ∞ := by
    rw [← he hd]
    exact (flat_smul A).trans_ne (ENNReal.mul_ne_top (by simp) (flat_base hΔ).ne)
  have ht (p : Plane) : Tendsto (fun i => ‖f i p‖ₑ) l (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_norm,norm_zero,ENNReal.ofReal_zero]
      using (ENNReal.continuous_ofReal.tendsto _).comp (hl p).norm
  simp_rw [fun i => he (hf i)]
  rw [← lintegral_zero (μ := (volume : Measure (Plane × Plane)))]
  refine tendsto_lintegral_filter_of_dominated_convergence (F := fun i => G (f i)) (G D)
    (.of_forall fun i => hg (hf i)) (.of_forall fun i => .of_forall fun p => ?_) hD ?_
  · have hn (x : Plane) : ‖f i x‖ₑ ≤ ‖D x‖ₑ := by
      rw [← ofReal_norm,← ofReal_norm,Real.norm_eq_abs,Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal ((hb i x).trans (le_abs_self (D x)))
    dsimp only [G]
    gcongr
    · exact hn _
    · exact hn _
  · filter_upwards [plane_ae_ne] with p hp
    have hk : ‖p.1-p.2‖ₑ ^ (-(2*Δ)) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_ne_zero (eNorm_ne_zero.mpr (sub_ne_zero.mpr hp)) eNorm_ne_top
    have hs := ENNReal.Tendsto.mul (ht p.1) (.inr ENNReal.zero_ne_top)
      (ht p.2) (.inr ENNReal.zero_ne_top)
    simpa only [G,mul_zero] using ENNReal.Tendsto.const_mul hs (.inr hk)

theorem dist_tendsto (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) {f g : ι → Plane → ℝ} {Y Z : ι → Lp ℝ 2 Q.toMeasure}
    (hf : ∀ i, RayReading hm c (f i) (Y i)) (hg : ∀ i, RayReading hm c (g i) (Z i))
    (hb : ∀ i p, |f i p - g i p| ≤ A * base (3-Δ) p)
    (hl : ∀ p, Tendsto (fun i => f i p - g i p) l (𝓝 0)) :
    Tendsto (fun i => dist (Y i) (Z i)) l (𝓝 0) := by
  have hc (i) : Measurable (f i - g i) := by
    obtain ⟨_,h₁,_⟩ := hf i
    obtain ⟨_,h₂,_⟩ := hg i
    exact (h₁.smooth.continuous.sub h₂.smooth.continuous).measurable
  have ht := flat_zero hΔ hc hb hl
  have hz := tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0:ℝ≥0∞)))
    ht (f := fun i => ENNReal.ofReal (dist (Y i) (Z i) ^ 2)) (fun _ => zero_le) fun i => distance hu hΔ.1 (hf i) (hg i)
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_zero,
    Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hh.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.RayReading
