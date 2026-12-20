module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Marginal

/-! Taking the delay to infinity rules out every speed greater than one
for a positive spectrum. No decay of the original energy measure is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter Set NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourier packetEnergyFourierKernel)
open scoped Topology

theorem ae_not_divergent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (F n))
    (hn : ∀ n q, 0 ≤ F n q) {C : ℝ}
    (hb : ∀ n, Integrable (F n) μ ∧ (∫ q, F n q ∂μ) ≤ C) :
    ∀ᵐ q ∂μ, ¬Tendsto (fun n => F n q) atTop atTop := by
  let G (n : ℕ) (q : Ω) := ENNReal.ofReal (F n q)
  have hg (n) : Measurable (G n) := (hm n).ennreal_ofReal
  have hlim := lintegral_liminf_le (μ := μ) (u := atTop) hg
  have hi : (∫⁻ q, liminf (fun n => G n q) atTop ∂μ) ≤ ENNReal.ofReal C := by
    apply hlim.trans
    apply le_trans (b := liminf (fun _ : ℕ => ENNReal.ofReal C) atTop)
    · refine liminf_le_liminf ?_
      refine Eventually.of_forall fun n => ?_
      exact (ofReal_integral_eq_lintegral_ofReal (hb n).1
        (Eventually.of_forall (hn n))).symm.trans_le (ENNReal.ofReal_le_ofReal (hb n).2)
    · simp
  filter_upwards [ae_lt_top (Measurable.liminf hg) (hi.trans_lt ENNReal.ofReal_lt_top).ne]
    with q hq ht
  exact hq.ne (ENNReal.tendsto_ofReal_atTop.comp ht).liminf_eq

variable {p : ℝ → ℝ → ℂ} {μ : FiniteMeasure EnergyPoint} {i : Fin 2} {d ρ : ℝ}

theorem weightedCosh_diverges (i : Fin 2) (d : ℝ) (hρ : 0 ≤ ρ) (q : EnergyPoint)
    (hq : q.1 < ρ * |q.2 i|) :
    Tendsto (fun n : ℕ => weightedCosh (d+(n+1)) (ρ*(n+1)) i q) atTop atTop := by
  have hs : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_exp_atTop.comp (hs.atTop_mul_const (sub_pos.mpr hq))
  apply tendsto_atTop_mono _ ((ht.atTop_mul_const (Real.exp_pos (-(d*q.1)))
    ).atTop_div_const (show (0:ℝ) < 2 by norm_num))
  intro n
  unfold weightedCosh
  simp only [Function.comp_apply]
  rw [← Real.exp_add,← Real.cosh_abs,abs_mul,abs_of_nonneg
    (show 0 ≤ ρ*((n:ℝ)+1) by positivity),Real.cosh_eq]
  rw [show (n+1)*(ρ*|q.2 i|-q.1) + -(d*q.1) =
      -( (d+(n+1))*q.1 ) + ρ*(n+1)*|q.2 i| by ring,Real.exp_add]
  rw [← mul_div_assoc]
  gcongr
  exact le_add_of_nonneg_right (Real.exp_nonneg _)

theorem Cross.speed_ae (h : Cross rightPlane p) (hp : PacketTrace μ i d p) (hd : 0 ≤ d)
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∀ᵐ q ∂μ.toMeasure, ρ * |q.2 i| ≤ q.1 := by
  obtain ⟨C,hC⟩ := h.weighted_cosh hp hd hμ hρ hρ'
  let F (n : ℕ) := weightedCosh (d+(n+1)) (ρ*(n+1)) i
  have hm (n) : Measurable (F n) := by unfold F weightedCosh; fun_prop
  have hn (n q) : 0 ≤ F n q := mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  filter_upwards [ae_not_divergent F hm hn
    (fun n => hC (n+1) (by positivity))] with q hq
  exact le_of_not_gt fun ht => hq (weightedCosh_diverges i d hρ q ht)

theorem Cross.speed (h : Cross rightPlane p) (hp : PacketTrace μ i d p) (hd : 0 ≤ d)
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) {q : EnergyPoint}
    (hq : q ∈ μ.toMeasure.support) : |q.2 i| ≤ q.1 := by
  have hlim : Tendsto (fun r : ℝ => r * |q.2 i|) (𝓝[<] 1) (𝓝 |q.2 i|) := by
    simpa only [id_eq,one_mul] using ((continuous_id.tendsto (1 : ℝ)).mul_const |q.2 i|
      ).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
  have hc : IsClosed {z : EnergyPoint | r * |z.2 i| ≤ z.1} :=
    isClosed_le (by fun_prop) continuous_fst
  exact Measure.support_subset_of_isClosed hc (h.speed_ae hp hd hμ (le_of_lt hr') hr) hq

theorem support_cone (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1)
    (h : ∀ i : Fin 2, ∃ (d : ℝ) (p : ℝ → ℝ → ℂ), 0 ≤ d ∧ Cross rightPlane p ∧ PacketTrace μ i d p) :
    μ.toMeasure.support ⊆ coordinateSpectralCone := by
  intro q hq i
  obtain ⟨d,p,hd,ht,hp⟩ := h i
  exact ht.speed hp hd hμ hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
