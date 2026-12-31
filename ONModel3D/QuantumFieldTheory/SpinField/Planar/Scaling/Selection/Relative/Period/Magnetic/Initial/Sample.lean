module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Layout
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate over all arities, color choices and positions in one
sample space. The two colors give an exponential cost absorbed by
the factorial bound on nearest-neighbor weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Finset Packing
open scoped ENNReal

abbrev Sample := Σ i : (Σ k : ℕ, Fin k → Fin 2), Points i.1

def draw {k : ℕ} (c : Fin k → Fin 2) (x : Points k) : Sample := ⟨⟨k,c⟩,x⟩

theorem measurable_draw {k : ℕ} (c : Fin k → Fin 2) : Measurable (draw c) :=
  fun _ h => MeasurableSpace.measurableSet_iInf.mp h ⟨k,c⟩

theorem measurable_sample {X : Type} [MeasurableSpace X] {f : Sample → X}
    (h : ∀ k (c : Fin k → Fin 2), Measurable fun x => f (draw c x)) : Measurable f :=
  fun _ hu => MeasurableSpace.measurableSet_iInf.mpr fun i => h i.1 i.2 hu

def sample : Measure Sample :=
  Measure.sum fun k : ℕ => Measure.sum fun c : Fin k → Fin 2 =>
    (Measure.pi fun _ : Fin k => cube).map (draw c)

theorem sample_sum {f : Sample → ℝ} (hm : Measurable f) (hf : Integrable f sample) :
    HasSum (fun k : ℕ => ∑ c : Fin k → Fin 2, ∫ x, f (draw c x) ∂Measure.pi (fun _ => cube))
      (∫ y, f y ∂sample) := by
  unfold sample at hf ⊢
  refine (hasSum_integral_measure hf).congr_fun fun k => ?_
  rw [integral_sum_measure ((integrable_sum_measure_iff.mp hf).1 k),tsum_fintype]
  exact sum_congr rfl fun c _ => (integral_map (measurable_draw c).aemeasurable
    hm.aestronglyMeasurable).symm

theorem sample_integrable {f : Sample → ℝ} {C B α : ℝ}
    (hB : 0 ≤ B) (hC : 0 < C) (ha : 0 ≤ α) (hu : 2*α < 3) (hm : Measurable f)
    (hf : ∀ k (c : Fin k → Fin 2) (x : Points k),
      |f (draw c x)| ≤ B * (C^k / k.factorial) * ∏ i, distance x i ^ (-α)) :
    Integrable f sample := by
  let I (k : ℕ) := ∫⁻ x : Points k, ENNReal.ofReal (∏ i, distance x i ^ (-α))
    ∂Measure.pi (fun _ => cube)
  have hs := cube_total (show 0 < 2*C by positivity) ha hu
  have ht : (∑' k, ENNReal.ofReal ((2*C)^k / k.factorial) * I k) < ∞ :=
    hs.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm.aestronglyMeasurable,?_⟩
  change (∫⁻ y, ‖f y‖ₑ ∂sample) < ∞
  rw [sample,lintegral_sum_measure]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
    (show ENNReal.ofReal B < ∞ from ENNReal.ofReal_lt_top) ht)
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro k
  dsimp only
  rw [lintegral_sum_measure,tsum_fintype]
  calc
    _ ≤ ∑ _c : Fin k → Fin 2, ENNReal.ofReal (B*(C^k / k.factorial))*I k := by
      refine sum_le_sum fun c _ => ?_
      rw [lintegral_map (hm.eNorm) (measurable_draw c)]
      unfold I
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hf k c x)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
        ← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc (ENNReal.ofReal B),← ENNReal.ofReal_mul hB]
      congr 2
      push_cast
      rw [mul_pow]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
