module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Limit
import Mathlib.Analysis.Real.Sqrt

/-! Pass an intertwining relation between two scalar packet readings to the
Gram limits, allowing a different testing vector at each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Filter MeasureTheory Stress.Shear.Net.Packet
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure X} [SigmaFinite μ]
    {F G : X → E}

private theorem shared_limit (hf : StronglyMeasurable F)
    (hi : Integrable (gram F F) (μ.prod μ)) (hg : StronglyMeasurable G)
    (T : X ≃ᵐ X) :
    Tendsto (fun n => ∫ x, (T ⁻¹' region μ G n).indicator (cut μ F n) x ∂μ)
      atTop (𝓝 (value μ F)) := by
  let A := fun n => T ⁻¹' region μ G n
  let D := fun n => (A n)ᶜ.indicator (cut μ F n)
  have ha (n) : MeasurableSet (A n) :=
    (region_measurable hg n).preimage T.measurable
  have hd (n) : Integrable (D n) μ := (cut_integrable hf n).indicator (ha n).compl
  have he (x : X) : ∀ᶠ n in atTop, D n x = 0 := by
    filter_upwards [eventually_mem_spanningSets μ (T x),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖G (T x)‖)] with n h₁ h₂
    exact Set.indicator_of_notMem (not_not.mpr (show x ∈ A n from ⟨h₁,h₂⟩)) _
  have hz : Tendsto (fun n => ∫ p, gram (D n) (D n) p ∂μ.prod μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ.prod μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖gram F F p‖)
      (fun n => (gram_integrable (hd n) (hd n)).aestronglyMeasurable)
      hi.norm (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · refine le_trans ?_ (cut_le μ μ F F n n p)
      simp only [gram,D,Set.indicator]
      split_ifs <;> simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he p.1] with n hn
    simp [gram,hn]
  have ht : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 0) := by
    simp_rw [← inner_eq (hd _) (hd _),real_inner_self_eq_norm_sq] at hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hz.sqrt
  have hm := (approx_limit hf hi).sub ht
  rw [sub_zero] at hm
  refine hm.congr fun n => ?_
  rw [approx,← integral_sub (cut_integrable hf n) (hd n)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change cut μ F n x - D n x = (A n).indicator (cut μ F n) x
  by_cases hx : x ∈ A n <;> simp [D,hx]

theorem packet_pair (hf : StronglyMeasurable F) (hg : StronglyMeasurable G)
    (hi : Integrable (gram F F) (μ.prod μ)) (hj : Integrable (gram G G) (μ.prod μ))
    (T : X ≃ᵐ X) (ht : MeasurePreserving T μ μ) (v w : E)
    (he : ∀ᵐ x ∂μ, ⟪v,F x⟫ = ⟪w,G (T x)⟫) :
    ⟪v,value μ F⟫ = ⟪w,value μ G⟫ := by
  have hm := shared_limit hf hi hg T
  have hn := shared_limit hg hj hf T.symm
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hm)
    (((tendsto_const_nhds (x := w)).inner (𝕜 := ℝ) hn).congr fun n => ?_)
  rw [← integral_inner ((cut_integrable hg n).indicator
       ((region_measurable hf n).preimage T.symm.measurable)),
    ← integral_inner ((cut_integrable hf n).indicator
       ((region_measurable hg n).preimage T.measurable)),
    ← ht.integral_comp T.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hf' : x ∈ region μ F n <;> by_cases hg' : T x ∈ region μ G n <;>
    simp [cut,hf',hg',hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
