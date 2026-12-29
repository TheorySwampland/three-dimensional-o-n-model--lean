module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Image
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Positivity

/-! Jensen's inequality is applied at a fixed field. Integrating its
weights against the field law then gives the actual finite table law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open scoped Classical

variable {A : Type} [Fintype A] {W : Reader A}

open MeasureTheory Finset
open QFTInfra.Foundation Critical Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info)
open scoped ENNReal

theorem mean_mem (W : Reader A) (n : ℕ) (f : (↥(box n) → A) → ℝ)
    (μ : FieldLaw 2) (p : ℕ) : MemLp (mean W n f) p μ.toMeasure :=
  MemLp.of_bound (mean_measurable W n f).aestronglyMeasurable
    (∑ x, |f x|) (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (abs_mean_le W n f ω))

private theorem jensen (W : Reader A) (n : ℕ) (f : (↥(box n) → A) → ℝ) (p : ℕ) (ω : Field 2) :
    ‖mean W n f ω‖^p ≤ ∑ x, probability W (box n) x ω * ‖f x‖^p := by
  have hv : ConvexOn ℝ Set.univ (fun u : ℝ => ‖u‖ ^ p) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) p
  have ht := Image.weight_total W (box n) ω
  have hp₀ : 0 < ∑ x, probability W (box n) x ω := by rw [ht]; exact one_pos
  have hu := hv.map_centerMass_le (p := f) (w := fun x => probability W (box n) x ω)
    (t := univ) (fun x _ => (Image.weight_bounds W (box n) x ω).1)
    hp₀ (fun _ _ => Set.mem_univ _)
  simpa only [centerMass,Function.comp_apply,smul_eq_mul,ht,inv_one,one_mul,mean,mul_comm (f _) _] using hu

variable [MeasurableSpace A] [MeasurableSingletonClass A] {μ : FieldLaw 2} {q : Letters A}

theorem mean_norm (hdraw : W.sensor.draw μ = q) {p : ℕ} (hp : 0 < p)
    (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    lpNorm (mean W n f) p μ.toMeasure ≤
      lpNorm ((Hilbert.tests q).expand (box n) f) p q.toMeasure := by
  have hi (x : ↥(box n) → A) :
      Integrable (fun ω => probability W (box n) x ω * ‖f x‖^p) μ.toMeasure :=
    Image.weighted_integrable (Image.weight_measurable W (box n) x)
      (Image.weight_bounds W (box n) x) (integrable_const _)
  have hm := mean_mem W n f μ p
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [LocalTest.table_moment _ _ _ _ hp]
    exact ENNReal.ofReal_ne_top
  rw [LocalTest.table_moment _ _ _ _ hp,
    hm.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp.ne') (by simp), ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ =>
    pow_nonneg (norm_nonneg _) _) ?_ (by positivity))
  refine (integral_mono hm.integrable_norm_pow' (integrable_finsetSum _ (fun x _ => hi x))
    (jensen W n f p)).trans_eq ?_
  rw [integral_finsetSum _ (fun x _ => hi x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_mul_const,← hdraw,Reference.Sensor.draw_entries]
  rfl

theorem mean_bound (hdraw : W.sensor.draw μ = q) {p : ℕ} (hp : 0 < p)
    {a : ℝ} (hw : Inside W a) (ha : a < 1/2) (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    Measurable[info {y : Point 2 | Critical.Interaction.radius y < 2*(n+1:ℝ)}] (mean W n f) ∧
      (∃ B : ℝ, ∀ ω, |mean W n f ω| ≤ B) ∧
      lpNorm (mean W n f) p μ.toMeasure ≤
        lpNorm ((Hilbert.tests q).expand (box n) f) p q.toMeasure :=
  ⟨mean_ball hw ha n f,⟨_,abs_mean_le W n f⟩,mean_norm hdraw hp n f⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
