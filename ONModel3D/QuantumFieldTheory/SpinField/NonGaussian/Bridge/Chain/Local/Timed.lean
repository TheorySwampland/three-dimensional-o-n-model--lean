module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TimedMiddle

/-! The square of a centred time on the paths through the origin is nonnegative in the scaling limit. The lattice inequality is summed over a small site window, and the window shrinks to the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap walk_nonneg weigh_nonneg)
open Marks (powerTime dose ensemble dose_nonneg dose_cont ensemble_integrable ensemble_bound)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ ψ b : Point 2 → ℝ} {y z : Point 2}

variable (W : World ν η U v)
include W

/-- The square of a centred time, averaged over a site window. -/
theorem timed_average (hπ : Spread r π) (hψ : Spread r ψ) (hf : Far δ π ψ) (hb : Leg t b) (hr : r < t) (hδ : 0 < δ) (h₀ : π ≠ 0)
    (c : ℝ) : 0 ≤ c^2*(∫ X, π X*(legsValue ν U v b b X/2))-4*c*(∫ X, π X*((∫ y, ψ y*crossValue ν U v b b X y)/4)) +
      2*(∫ X, π X*(bothMass ν U v ψ b X/16))+4*(double ψ ψ (slab ν U v t b π)).toReal := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have C := cast hπ h₀ hψ hψ hb hb hf hf hr hδ
  obtain ⟨Λ₀,g₀⟩ := furnish W C
  obtain ⟨Λ₁,g₁⟩ := plain_limits W hπ hb hr
  obtain ⟨Λ₂,g₂⟩ := cross_limits W hπ hψ hf hb hb hr hδ
  obtain ⟨Λ₃,g₃⟩ := arms_limits W hπ hψ hf hb hr hδ
  obtain ⟨Λ₄,g₄⟩ := tail_upper W hπ hψ hf hb hr hδ (show 0 < ε/4 by positivity)
  let Λ : ι → Finset Site := fun i => Λ₀ i ∪ (Λ₁ i ∪ (Λ₂ i ∪ (Λ₃ i ∪ Λ₄ i)))
  have s₀ (i : ι) : Λ₀ i ⊆ Λ i := Finset.subset_union_left
  have s₁ (i : ι) : Λ₁ i ⊆ Λ i := Finset.subset_union_left.trans Finset.subset_union_right
  have s₂ (i : ι) : Λ₂ i ⊆ Λ i := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have s₃ (i : ι) : Λ₃ i ⊆ Λ i := ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right).trans
    Finset.subset_union_right
  have s₄ (i : ι) : Λ₄ i ⊆ Λ i := ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right).trans
    Finset.subset_union_right
  obtain ⟨H⟩ := g₀ Λ (.of_forall s₀)
  have l₁ := g₁ Λ (.of_forall s₁)
  have l₂ := g₂ Λ (.of_forall s₂)
  have l₃ := g₃ Λ (.of_forall s₃)
  have l₄ := g₄ Λ (.of_forall s₄)
  have hs : ∀ᶠ i in (U : Filter ι), 0 ≤ c^2*plainSum (Λ i) ν (v i) π b b-4*c*crossSum (Λ i) ν (v i) π b ψ b +
      2*armsSum (Λ i) ν (v i) π b ψ ψ b+4*tailSum (Λ i) ν (v i) π b ψ ψ b := by
    rw [← H.push,eventually_map]
    exact .of_forall fun i => H.square hπ.nonneg i 0 0 c
  have hl := (((l₁.const_mul (c^2)).sub (l₂.const_mul (4*c))).add (l₃.const_mul 2)).add_const
    (4*((double ψ ψ (slab ν U v t b π)).toReal+ε/4))
  have h := ge_of_tendsto hl ((hs.and l₄).mono fun i hi => (by linarith only [hi.1,hi.2] :
    0 ≤ c^2*plainSum (Λ i) ν (v i) π b b-4*c*crossSum (Λ i) ν (v i) π b ψ b+2*armsSum (Λ i) ν (v i) π b ψ ψ b +
      4*((double ψ ψ (slab ν U v t b π)).toReal+ε/4)))
  linarith only [h]

omit W in
/-- The average over a peak is close to the value at its centre. -/
theorem peak_average {f : Point 2 → ℝ} {ε : ℝ} (hπ : Peak 0 δ π) (hi : Integrable fun X => π X*f X)
    (h : ∀ X, ‖X‖ < δ → |f X-f 0| ≤ ε) : |(∫ X, π X*f X)-f 0| ≤ ε := by
  have h₁ (X : Point 2) : |π X*(f X-f 0)| ≤ π X*ε := by
    rw [abs_mul,abs_of_nonneg (hπ.nonneg X)]
    by_cases hX : π X = 0
    · rw [hX,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (h X (by simpa only [sub_zero] using hπ.near X hX)) (hπ.nonneg X)
  have e : (∫ X, π X*f X)-f 0 = ∫ X, π X*(f X-f 0) := by
    have : ∫ X, π X*f 0 = f 0 := by rw [integral_mul_const,hπ.mass,one_mul]
    simp only [mul_sub]
    rw [integral_sub hi (hπ.integrable.mul_const _),this]
  rw [e]
  refine abs_le.mpr ?_
  have h₂ : Integrable fun X => π X*(f X-f 0) := by
    simp only [mul_sub]
    exact hi.sub (hπ.integrable.mul_const _)
  have h₃ : ∫ X, π X*ε = ε := by rw [integral_mul_const,hπ.mass,one_mul]
  have h₄ : ∫ X, π X*(-ε) = -ε := by rw [integral_mul_const,hπ.mass,one_mul]
  constructor
  · rw [← h₄]
    exact integral_mono (hπ.integrable.mul_const _) h₂ fun X => by
      have := (abs_le.mp (h₁ X)).1
      simp only
      linarith only [this]
  · exact (integral_mono h₂ (hπ.integrable.mul_const _) fun X => (abs_le.mp (h₁ X)).2).trans_eq h₃

/-- The square of a centred time on the paths through the origin is nonnegative. -/
theorem lawful_timed (ht : 0 < t) : Timed (limitField ν U v t) t := by
  intro b ψ hb hψ _ c
  have h₀ : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
  obtain ⟨r,δ,hr,hδ,hxr,hA⟩ := hψ.around h₀
  have hψ₀ := hA 0 (by rw [sub_self,norm_zero]; exact hδ.le)
  have hψs : Spread r ψ := ⟨hψ₀.continuous,hψ₀.nonneg,hψ₀.inside⟩
  obtain ⟨hD,hDl⟩ := tail_continuous W ht hb hψ
  have ho : IsOpen {x : Point 2 | ‖x‖ < t} := isOpen_lt continuous_norm continuous_const
  let J := fun X => legsValue ν U v b b X/2
  let N := fun X => (∫ y, ψ y*crossValue ν U v b b X y)/4
  let B := fun X => bothMass ν U v ψ b X/16
  have cJ (X : Point 2) (hX : ‖X‖ < t) : ContinuousAt J X := ((continuous_legs W hb hb).continuousAt (ho.mem_nhds hX)).div_const 2
  have cN (X : Point 2) (hX : Around r δ X ψ) (hX' : ‖X‖ < t) : ContinuousAt N X :=
    (continuousAt_seq fun Y hY => (cross_mass W hb hb hX hr hδ hX').2 Y hY).div_const 4
  have cB : ContinuousAt B 0 := (both_continuous W hψ₀ hb hδ hr).div_const 16
  have hJ : (limitField ν U v t).J b b 0 = J 0 := field_J h₀
  have hN : (mass ψ ((limitField ν U v t).n b b 0)).toReal = N 0 := by
    rw [(cross_mass W hb hb hψ₀ hr hδ h₀).1,ENNReal.toReal_ofReal (div_nonneg (cross_mass_nonneg W hb hb hψ₀ hr hδ h₀) (by norm_num))]
  have hB : (double ψ ψ ((limitField ν U v t).s b b 0)).toReal = B 0 := by
    rw [both_mass W hb hψ₀ hr hδ h₀,ENNReal.toReal_ofReal (div_nonneg (both_mass_nonneg W hb hψ₀ hr hδ h₀) (by norm_num))]
  change 0 ≤ c^2*(limitField ν U v t).J b b 0-4*c*(mass ψ ((limitField ν U v t).n b b 0)).toReal +
    2*((double ψ ψ ((limitField ν U v t).s b b 0)).toReal+2*(tailAt ν U v t b ψ 0).toReal)
  rw [hJ,hN,hB]
  have key (ε : ℝ) (hε : 0 < ε) : 0 ≤ c^2*J 0-4*c*N 0+2*(B 0+2*(tailAt ν U v t b ψ 0).toReal)+(c^2+4*|c|+6)*ε := by
    have near {f : Point 2 → ℝ} (hf : ContinuousAt f 0) : ∀ᶠ X in 𝓝 (0:Point 2), |f X-f 0| ≤ ε :=
      (Metric.tendsto_nhds.mp hf.tendsto ε hε).mono fun X hX => (by rwa [Real.dist_eq] at hX : |f X-f 0| < ε).le
    have hD' : ∀ᶠ X in 𝓝 (0:Point 2), tailAt ν U v t b ψ X ≤ tailAt ν U v t b ψ 0+ENNReal.ofReal ε :=
      (hDl.eventually (gt_mem_nhds (ENNReal.lt_add_right hD (ENNReal.ofReal_pos.mpr hε).ne'))).mono fun X hX => hX.le
    obtain ⟨ρ₀,hρ₀,hh⟩ := Metric.eventually_nhds_iff.mp (((near (cJ 0 h₀)).and (near (cN 0 hψ₀ h₀))).and ((near cB).and hD'))
    have hr₀ : 0 < r := by rwa [norm_zero] at hxr
    let ρ := min ρ₀ (min (δ/2) r)
    have hρ : 0 < ρ := by positivity
    have ρ₁ : ρ ≤ ρ₀ := min_le_left ..
    have ρ₂ : ρ ≤ δ/2 := (min_le_right ..).trans (min_le_left ..)
    have ρ₃ : ρ ≤ r := (min_le_right ..).trans (min_le_right ..)
    obtain ⟨π,hπ⟩ := exists_peak (0:Point 2) hρ
    have hπn (X : Point 2) (hX : π X ≠ 0) : ‖X‖ < ρ := by simpa only [sub_zero] using hπ.near X hX
    have hπs : Spread r π := ⟨hπ.continuous,hπ.nonneg,fun X hX => ((hπn X hX).le.trans ρ₃)⟩
    have hf : Far δ π ψ := fun X Y hX hY => by
      rw [dist_comm]
      exact (hA X (by rw [sub_zero]; linarith only [hπn X hX,ρ₂,hδ])).away Y hY
    have hh' (X : Point 2) (hX : ‖X‖ < ρ) := hh (y := X) (by rw [dist_zero_right]; exact hX.trans_le ρ₁)
    have hπ₀ : π ≠ 0 := fun h => by
      have := hπ.mass; rw [h] at this; simp at this
    have C := cast hπs hπ₀ hψs hψs hb hb hf hf hr hδ
    have a₁ := peak_average hπ (C.integrable (Φ := J) fun X hX => cJ X ((C.closed hX).trans_lt hr)) fun X hX => (hh' X hX).1.1
    have a₂ := peak_average hπ (C.integrable (Φ := N) fun X hX => cN X (C.mark_closed hX 0) ((C.closed hX).trans_lt hr))
      fun X hX => (hh' X hX).1.2
    have a₃ := peak_average hπ (both_integrable W hπs hψs hf hb hr hδ) fun X hX => (hh' X hX).2.1
    have a₄ : (double ψ ψ (slab ν U v t b π)).toReal ≤ (tailAt ν U v t b ψ 0).toReal+ε := by
      have g : double ψ ψ (slab ν U v t b π) ≤ tailAt ν U v t b ψ 0+ENNReal.ofReal ε := by
        rw [slab_swap W hπs hψs hψs hf hf hb hr hδ]
        calc _ ≤ ∫⁻ X, ENNReal.ofReal (π X)*(tailAt ν U v t b ψ 0+ENNReal.ofReal ε) := lintegral_mono fun X => by
              by_cases hX : π X = 0
              · rw [hX,ENNReal.ofReal_zero,zero_mul,zero_mul]
              · exact mul_le_mul_right (hh' X (hπn X hX)).2.2 _
          _ = _ := by
            rw [lintegral_mul_const _ hπ.continuous.measurable.ennreal_ofReal,
              ← ofReal_integral_eq_lintegral_ofReal hπ.integrable (.of_forall hπ.nonneg),hπ.mass,ENNReal.ofReal_one,one_mul]
      have g' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD,ENNReal.ofReal_ne_top⟩) g
      rwa [ENNReal.toReal_add hD ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε.le] at g'
    have h := timed_average W hπs hψs hf hb hr hδ hπ₀ c
    have b₁ := mul_le_mul_of_nonneg_left (abs_le.mp a₁).2 (sq_nonneg c)
    have b₂ : -(c*((∫ X, π X*N X)-N 0)) ≤ |c| *ε := (neg_le_abs _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left a₂ (abs_nonneg c))
    have b₃ := (abs_le.mp a₃).2
    change 0 ≤ c^2*(∫ X, π X*J X)-4*c*(∫ X, π X*N X)+2*(∫ X, π X*B X)+4*(double ψ ψ (slab ν U v t b π)).toReal at h
    change (∫ X, π X*B X)-B 0 ≤ ε at b₃
    linarith only [h,b₁,b₂,b₃,a₄]
  have hl : Tendsto (fun ε : ℝ => c^2*J 0-4*c*N 0+2*(B 0+2*(tailAt ν U v t b ψ 0).toReal)+(c^2+4*|c|+6)*ε) (𝓝[>] 0)
      (𝓝 (c^2*J 0-4*c*N 0+2*(B 0+2*(tailAt ν U v t b ψ 0).toReal)+(c^2+4*|c|+6)*0)) :=
    ((by fun_prop : Continuous fun ε : ℝ => c^2*J 0-4*c*N 0+2*(B 0+2*(tailAt ν U v t b ψ 0).toReal)+(c^2+4*|c|+6)*ε).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  rwa [mul_zero,add_zero] at this

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
