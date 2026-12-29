module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative.Step

/-! The total mass discrepancy is stable under a common weak
field limit and under almost sure approximation of each reader.
Both statements are uniform in the number of letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter
open Meet.Restart (Regular)
open UniqueCFT.Report (Law)
open scoped Topology

variable {A : Type} [Fintype A] {U V : Reader A}
    {μ : FieldLaw 2} {P Q : ℕ → Reader A}

theorem discrepancy (p q : Law A) : ∑ b, |p.mass b - q.mass b| ≤ 2 := by
  calc
    _ ≤ ∑ b, (p.mass b + q.mass b) := Finset.sum_le_sum fun b _ => by
      simpa only [abs_of_pos (p.positive _),abs_of_pos (q.positive _)]
        using abs_sub (p.mass b) (q.mass b)
    _ = 2 := by rw [Finset.sum_add_distrib,p.total,q.total,one_add_one_eq_two]

theorem discrepancy_convergence (hP : Sensor.Approaches μ P U)
    (hQ : Sensor.Approaches μ Q V) (k : ℕ) :
    Tendsto (fun n => ∫ ω, Variation (signed (P n) (Q n)) ω ^ k ∂μ.toMeasure) atTop
      (𝓝 (∫ ω, Variation (signed U V) ω ^ k ∂μ.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ)^k) ?_
    (integrable_const _) ?_ ?_
  · intro n
    refine Measurable.aestronglyMeasurable ((Finset.measurable_sum _ ?_).pow_const k)
    exact fun b _ => (((P n).measurable b).sub ((Q n).measurable b)).abs
  · intro n
    refine .of_forall fun ω => ?_
    rw [norm_pow,Real.norm_of_nonneg (variation_nonneg _ _)]
    exact pow_le_pow_left₀ (variation_nonneg _ _) (discrepancy _ _) _
  filter_upwards [hP,hQ] with ω hp hq
  exact (tendsto_finsetSum _ fun b _ => ((hp b).sub (hq b)).abs).pow k

variable {ι Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
    {l : Filter ι} [l.NeBot] {s : ι → Ω → Field 2} {u : ι → ℝ} {B : ℝ}

theorem discrepancy_weak (hu : Regular U) (hv : Regular V)
    (hs : ∀ i, Measurable (s i))
    (hm : Tendsto (fun i => ν.map (s i)) l (𝓝 μ))
    (ht : Tendsto u l (𝓝 1))
    (hb : ∀ᶠ i in l, (∫ x, ∑ b, |(U.law (u i • s i x)).mass b - (V.law (s i x)).mass b|
      ∂ν.toMeasure) ≤ B) :
    (∫ ω, Variation (signed U V) ω ∂μ.toMeasure) ≤ B := by
  let f (ω : Field 2) (t : ℝ) := ∑ b, |(U.law (t • ω)).mass b - (V.law ω).mass b|
  have hf : Continuous (Function.uncurry f) := continuous_finsetSum _ fun b _ =>
    (((hu b).comp (continuous_snd.smul continuous_fst)).sub ((hv b).comp continuous_fst)).abs
  have h (ω t) : ‖f ω t‖ ≤ 2 := by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact discrepancy _ _
  have ht' : (∫ ω, f ω 1 ∂μ.toMeasure) ≤ B := by
    refine minimum hm ht hf h fun ε hε => ?_
    filter_upwards [hb] with i hi
    have hc : Continuous (fun ω => f ω (u i)) := hf.comp (continuous_id.prodMk continuous_const)
    rw [ProbabilityMeasure.toMeasure_map,integral_map (hs i).aemeasurable hc.aestronglyMeasurable]
    exact hi.trans (le_add_of_nonneg_right hε.le)
  simpa only [f,one_smul,Variation,signed] using ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
