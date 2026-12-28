module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Origin
import Mathlib.Tactic.FieldSimp
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! The logarithm of the joint density against Haar and independent
standard Gaussian coordinates grows at most linearly in the reports.
No uniform bound on the white observations is imposed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Ramp.White (Tag Sample On)
open Channel (Data)
open scoped ENNReal
variable {K I E : Type} [Fintype K] [Fintype I] [Fintype E] [DecidableEq I]

namespace Channel

variable (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

def ratio (p : Data I K) :=
  A.evidence g S p / (vacuum g 1 * Heat.pdf 1 0 p.2)

def logRatio (p : Data I K) := Real.log (A.ratio g S p)

theorem ratio_pos (p : Data I K) : 0 < A.ratio g S p :=
  div_pos (A.evidence_pos ..) (mul_pos (vacuum_pos ..) (Heat.pdf_pos one_pos ..))

theorem ratio_meas : Measurable (A.ratio g S) := by
  have hm : Measurable (fun p : Data I K => Heat.pdf 1 0 p.2) :=
    Heat.measurable_pdf (W := fun _ : I → Spin 2 => (0:K → ℝ)) measurable_const 1
  unfold ratio
  exact (A.evidence_continuous g S).measurable.div (hm.const_mul (vacuum g 1))

theorem logRatio_meas : Measurable (A.logRatio g S) := (A.ratio_meas g S).log

theorem logRatio_pins : UsesPins S (A.logRatio g S) := by
  intro ξ η y
  have he : A.evidence g S (ξ,y) = A.evidence g S (splice S η ξ,y) := by
    apply integral_congr_ae
    refine ae_of_all _ fun σ => ?_
    have hs : splice S σ (splice S η ξ) = splice S σ ξ := by
      funext i
      by_cases hi : i ∈ S <;> simp [splice,hi]
    rw [A.weight_one,A.weight_one,hs]
  simp only [logRatio,ratio,he]

/-- The exact density on the product of Haar and unshifted
Gaussian coordinates. -/
theorem reference :
    (A.joint g S).toMeasure = ((LeeYang.prior I 2).prod (Heat.noise K)).withDensity
      (fun p => ENNReal.ofReal (A.ratio g S p)) := by
  have hn : Heat.noise K = volume.withDensity
      (fun z : K → ℝ => ENNReal.ofReal (Heat.pdf 1 0 z)) := by
    simpa using Heat.noise_density one_pos (0 : K → ℝ)
  have ht : Measurable (fun z : K → ℝ => ENNReal.ofReal (Heat.pdf 1 0 z)) :=
    ((Heat.continuous_pdf 1).measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hm : Measurable (fun p : Data I K => ENNReal.ofReal (Heat.pdf 1 0 p.2)) :=
    ht.comp measurable_snd
  rw [hn,prod_withDensity_right ht,← withDensity_mul _ hm (A.ratio_meas g S).ennreal_ofReal]
  change ((LeeYang.prior I 2).prod volume).withDensity
    (fun p => ENNReal.ofReal (A.evidence g S p / vacuum g 1)) = _
  congr 1
  funext p
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (Heat.pdf_pos one_pos _ _).le,
    ratio]
  congr 1
  have hp := Heat.pdf_pos one_pos (0 : K → ℝ) p.2
  have hq := vacuum_pos g 1
  field_simp

def envelope (y : K → ℝ) := (∑ k, |y k| * |A.amp k|) + |A.energy / 2|

omit [Fintype I] [DecidableEq I] in
theorem exponent_le (σ : I → Spin 2) (y : K → ℝ) :
    |(∑ k, y k * A.signal σ k) - (∑ k, A.signal σ k ^ 2) / 2| ≤ A.envelope y := by
  have he : (∑ k, A.signal σ k ^ 2) = A.energy := A.square σ
  rw [he]
  refine (abs_sub ..).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun i _ => ?_)) le_rfl)
  rw [abs_mul,signal,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (coord_bound ..))
    (abs_nonneg _)

theorem logRatio_bound (p : Data I K) :
    |A.logRatio g S p| ≤
      |Real.log (fixedVacuum g S p.1 1 / vacuum g 1)| + A.envelope p.2 := by
  let b := Heat.pdf 1 0 p.2
  let d := A.envelope p.2
  let u := fun η => density g 1 (splice S η p.1)
  let v := (A.tilt g S p.1 p.2).weight 1
  have hb : 0 < b := Heat.pdf_pos one_pos ..
  have hu : Integrable u (LeeYang.prior I 2) :=
    ((density_one g).comp ((continuous_splice S).comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hv : Integrable v (LeeYang.prior I 2) :=
    ((A.tilt g S p.1 p.2).weight_cont 1).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw (η) : u η * (b * Real.exp (-d)) ≤ v η ∧ v η ≤ u η * (b * Real.exp d) := by
    unfold v
    rw [A.weight_one,shifted_pdf]
    have he := abs_le.mp (A.exponent_le (splice S η p.1) p.2)
    exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr he.1) hb.le) (density_pos ..).le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr he.2) hb.le) (density_pos ..).le⟩
  have hl := integral_mono (hu.mul_const _) hv (fun η => (hw η).1)
  have hr := integral_mono hv (hu.mul_const _) (fun η => (hw η).2)
  rw [integral_mul_const] at hl hr
  have hx := vacuum_pos g 1
  have hz := fixed_pos g S p.1 1
  have hp := div_pos hz hx
  have h₁ : fixedVacuum g S p.1 1 / vacuum g 1 * Real.exp (-d) ≤ A.ratio g S p := by
    rw [ratio,le_div_iff₀ (mul_pos hx hb)]
    refine le_trans ?_ hl
    change _ ≤ fixedVacuum g S p.1 1 * (b * _)
    change _ * (vacuum g 1 * b) ≤ _
    exact le_of_eq (by field_simp)
  have h₂ : A.ratio g S p ≤ fixedVacuum g S p.1 1 / vacuum g 1 * Real.exp d := by
    rw [ratio,div_le_iff₀ (mul_pos hx hb)]
    refine hr.trans ?_
    change fixedVacuum g S p.1 1 * (b * _) ≤ _
    change _ ≤ _ * (vacuum g 1 * b)
    exact le_of_eq (by field_simp)
  have ht := Real.log_le_log (mul_pos hp (Real.exp_pos _)) h₁
  have hb' := Real.log_le_log (A.ratio_pos g S p) h₂
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp] at ht hb'
  rw [logRatio,abs_le]
  constructor
  · exact le_trans (by rw [neg_add]; exact add_le_add (neg_abs_le _) le_rfl) ht
  exact hb'.trans (add_le_add (le_abs_self _) le_rfl)

end Channel

namespace Layout

variable {Λ S : Finset Site} {X : ℝ} {A : Channel ↥Λ K} {D : Finset Tag} (l : Layout A X D)
    (g : NonGaussian.Bridge.Graph ↥Λ E) (T : Finset ↥Λ)

theorem log_integrable (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    Integrable (fun p => A.logRatio g T (l.project p)) (Ramp.White.law μ X) := by
  have hc : Continuous (fun ξ => |Real.log (fixedVacuum g T ξ 1 / vacuum g 1)|) :=
    ((((fixed_cont g T).comp (continuous_id.prodMk continuous_const)).div_const _).log
      fun ξ => (div_pos (fixed_pos g T ξ 1) (vacuum_pos g 1)).ne').abs
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have he : Integrable (fun p => A.envelope (l.project p).2) (Ramp.White.law μ X) :=
    (integrable_finsetSum _ (fun i _ =>
      (Ramp.White.integrable_axis μ X (l.index i).1.val (l.index i).2).abs.mul_const
        |A.amp i|)).add (integrable_const |A.energy / 2|)
  refine ((integrable_const B).add he).mono'
    ((A.logRatio_meas g T).comp l.project_meas).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  refine (A.logRatio_bound g T _).trans (add_le_add ?_ le_rfl)
  simpa only [Real.norm_eq_abs,abs_abs] using hB (l.project p).1 (Set.mem_univ _)

end Layout

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
