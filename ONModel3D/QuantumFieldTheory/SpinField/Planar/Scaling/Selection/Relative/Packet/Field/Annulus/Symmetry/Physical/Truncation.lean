module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Limit

/-! Moving cutoffs for a vector packet. An extra measurable indicator can
be removed in the limit using the integrable Gram kernel on pairs of
points. A scalar test need not act integrably on the untruncated function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Truncation

open Filter MeasureTheory Stress.Shear.Net
open scoped Topology RealInnerProductSpace

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
  [CompleteSpace E] {F : X → E} {G : Y → E}

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem region_full (μ : Measure X) [SigmaFinite μ] (F : X → E) (x : X) :
    ∀ᶠ n in atTop, x ∈ Packet.region μ F n := by
  filter_upwards [eventually_mem_spanningSets μ x,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖F x‖)] with n hn he
  exact ⟨hn,he⟩

private theorem discard {D : ℕ → Set X} (hf : StronglyMeasurable F)
    (hi : Integrable (Packet.gram F F) (μ.prod μ))
    (hd : ∀ n, MeasurableSet (D n)) (he : ∀ x, ∀ᶠ n in atTop, x ∈ D n) :
    Tendsto (fun n => ∫ x, (D n).indicator (Packet.cut μ F n) x ∂μ)
      atTop (𝓝 (Packet.value μ F)) := by
  let H := fun n => (D n)ᶜ.indicator (Packet.cut μ F n)
  have hh (n : ℕ) : Integrable (H n) μ :=
    (Packet.cut_integrable hf n).indicator (hd n).compl
  have hz : Tendsto (fun n => ∫ p, Packet.gram (H n) (H n) p ∂μ.prod μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ.prod μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖Packet.gram F F p‖)
      (fun n => (Packet.gram_integrable (hh n) (hh n)).aestronglyMeasurable)
      hi.norm (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · refine le_trans ?_ (Packet.cut_le μ μ F F n n p)
      simp only [Packet.gram,H,Set.indicator]
      split_ifs <;> simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he p.1] with n hn
    simp [Packet.gram,H,hn]
  have ht : Tendsto (fun n => ∫ x, H n x ∂μ) atTop (𝓝 0) := by
    simp_rw [← Packet.inner_eq (hh _) (hh _),real_inner_self_eq_norm_sq] at hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hz.sqrt
  have ht' := (Packet.approx_limit hf hi).sub ht
  rw [sub_zero] at ht'
  refine ht'.congr ?_
  intro n
  rw [Packet.approx,← integral_sub (Packet.cut_integrable hf n) (hh n)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ D n <;> simp [H,hx]

theorem equal (hf : StronglyMeasurable F) (hg : StronglyMeasurable G)
    (hi : Integrable (Packet.gram F F) (μ.prod μ)) (hj : Integrable (Packet.gram G G) (ν.prod ν))
    (T : X ≃ᵐ Y) (ht : MeasurePreserving T μ ν) (v : E)
    (he : ∀ᵐ x ∂μ, ⟪v,F x⟫ = ⟪v,G (T x)⟫) :
    ⟪v,Packet.value μ F⟫ = ⟪v,Packet.value ν G⟫ := by
  let A := fun n => T ⁻¹' Packet.region ν G n
  let B := fun n => T.symm ⁻¹' Packet.region μ F n
  have ha (n) : MeasurableSet (A n) :=
    (Packet.region_measurable hg n).preimage T.measurable
  have hb (n) : MeasurableSet (B n) :=
    (Packet.region_measurable hf n).preimage T.symm.measurable
  have hm := discard hf hi ha fun x => region_full ν G (T x)
  have hn := discard hg hj hb fun y => region_full μ F (T.symm y)
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hm)
    (((tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hn).congr fun n => ?_)
  rw [← integral_inner ((Packet.cut_integrable hg n).indicator (hb n)),
    ← integral_inner ((Packet.cut_integrable hf n).indicator (ha n)),
    ← ht.integral_comp T.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hf' : x ∈ Packet.region μ F n <;> by_cases hg' : T x ∈ Packet.region ν G n <;>
    simp [A,B,Packet.cut,hf',hg',hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Truncation
end
