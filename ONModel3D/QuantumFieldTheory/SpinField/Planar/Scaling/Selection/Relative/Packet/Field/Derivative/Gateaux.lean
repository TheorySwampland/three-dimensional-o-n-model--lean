module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Variation

/-! An exact perturbation at the input identifies the difference quotient
at the output. The private array estimate dominates the whole quotient
by a fixed constant, allowing passage to the field integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Filter Reference MeasureTheory UniqueCFT.Report QFTInfra.Foundation Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

variable {A : Type} [Fintype A] {m : ℕ}

theorem direction (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) (P : ℕ → Reader A)
    (hp : ∀ n, signed (P n) W = t n • V) (ω : Field 2) (b : A) :
    Tendsto (fun n => (t n)⁻¹ * signed (Sensor.step Δ K (P n)) (Sensor.step Δ K W) ω b)
      atTop (𝓝 ((G Δ K W V) ω b)) := by
  have hd := (derivative Δ K W V ω b).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  refine (hd.comp ht).congr fun n => ?_
  simp only [Function.comp_apply,zero_add,ray_update Δ K W V (hp n),ray_zero,signed,smul_eq_mul]

theorem gateaux (Δ : ℝ) (K : Channel (width m) A) (W : Reader A) (V : Field 2 → A → ℝ)
    {μ : FieldLaw 2} (hV : ∀ b, Measurable fun ω => V ω b)
    (hb : ∃ C, ∀ ω, Variation V ω ≤ C)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ U : Reader A, signed U W = t • V ∧
      (∫ ω, Variation (signed (Sensor.step Δ K U) (Sensor.step Δ K W)) ω ^ 2 ∂μ.toMeasure) ≤
        (∫ ω, Variation (signed U W) ω ^ 2 ∂μ.toMeasure)/4) :
    (∫ ω, Variation (G Δ K W V) ω ^ 2 ∂μ.toMeasure) ≤
      (∫ ω, Variation V ω ^ 2 ∂μ.toMeasure)/4 := by
  obtain ⟨C,hC⟩ := hb
  let Q := fun (t : ℝ) (ω : Field 2) (b : A) => t⁻¹ *
    (ray Δ K W V ω b t - ray Δ K W V ω b 0)
  have he (t : ℝ) {U} (ht : signed U W = t • V) :
      Q t = t⁻¹ • signed (Sensor.step Δ K U) (Sensor.step Δ K W) := by
    funext ω b
    simp only [Q,ray_update Δ K W V ht,ray_zero,signed,Pi.smul_apply,smul_eq_mul]
  have hm (t) : Measurable fun ω => Variation (Q t) ω ^ 2 := by
    apply Measurable.pow_const
    apply Finset.measurable_sum
    intro a _
    refine Measurable.abs (Measurable.const_mul ?_ _)
    simp_rw [ray_zero]
    refine Measurable.sub ?_ ((Sensor.step Δ K W).measurable a)
    exact Finset.measurable_sum _ fun x _ =>
      (Finset.measurable_prod _ fun j _ =>
        ((W.measurable (x j)).comp (child_measurable Δ m j.val)).add
          (((hV (x j)).comp (child_measurable Δ m j.val)).const_mul t)).mul_const _
  have hl (ω : Field 2) : Tendsto (fun t => Variation (Q t) ω ^ 2)
      (𝓝[>] (0:ℝ)) (𝓝 (Variation (G Δ K W V) ω ^ 2)) := by
    refine Tendsto.pow (tendsto_finsetSum _ fun a _ => Tendsto.abs ?_) 2
    simpa only [zero_add,smul_eq_mul] using
      (derivative Δ K W V ω a).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ.toMeasure)
    (F := fun t ω => Variation (Q t) ω ^ 2)
    (fun _ => ((Fintype.card ↥K.cell:ℝ)*C)^2)
    (.of_forall fun t => (hm t).aestronglyMeasurable)
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ ω ∂μ.toMeasure,
      ‖Variation (Q t) ω ^ 2‖ ≤ ((Fintype.card ↥K.cell:ℝ)*C)^2 from by
        filter_upwards [h,self_mem_nhdsWithin] with t ⟨U,hu,_⟩ (hp : 0 < t)
        refine .of_forall fun ω => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (variation_nonneg _ _) ?_ _
        rw [he _ hu,variation_smul,abs_inv,abs_of_pos hp,inv_mul_le_iff₀ hp]
        refine (Sensor.bound Δ K U W ω).trans ?_
        have hs (j : ↥K.cell) :
            Variation (signed U W) (child Δ m ω j.val) ≤ t*C := by
          rw [hu,variation_smul,abs_of_pos hp]
          exact mul_le_mul_of_nonneg_left (hC _) hp.le
        simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm,
          Variation,signed,child,Reader.sensor] using
          (Finset.sum_le_sum (s := Finset.univ) fun j _ => hs j))
    (integrable_const _) (.of_forall hl)
  refine le_of_tendsto ht ?_
  filter_upwards [h,self_mem_nhdsWithin] with t ⟨U,hu,hh⟩ (hp : 0 < t)
  rw [he _ hu]
  simp_rw [variation_smul,mul_pow,integral_const_mul]
  rw [hu] at hh
  simp_rw [variation_smul,mul_pow,integral_const_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  rw [← mul_div_assoc,← mul_assoc,← mul_pow,abs_inv,inv_mul_cancel₀ (abs_pos.mpr hp.ne').ne',
    one_pow,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
