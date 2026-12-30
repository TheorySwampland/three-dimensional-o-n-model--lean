module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Shutter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Mollify
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! If the flux around a bounded operator is the energy, then the current acts
as the energy on the vector of its smooth average, up to the average acting
on the current of the vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {X : H →L[ℂ] H} {a r q : ℝ} {γ : ℝ → ℝ}

omit [CompleteSpace H] in
private theorem blend_integrable (hs : Strong (time R)) (hγ : Continuous γ) (cγ : HasCompactSupport γ) (v : H) :
    Integrable fun t => γ t • time R t v :=
  (hγ.smul (hs v)).integrable_of_hasCompactSupport cγ.smul_right

/-- The average of the group itself with a weight. -/
private def blend (hs : Strong (time R)) (γ : ℝ → ℝ) (hγ : Continuous γ) (cγ : HasCompactSupport γ) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ t, γ t • time R t v
      map_add' := fun v w => by
        simp only [map_add,smul_add]
        exact integral_add ((hγ.smul (hs v)).integrable_of_hasCompactSupport cγ.smul_right)
          ((hγ.smul (hs w)).integrable_of_hasCompactSupport cγ.smul_right)
      map_smul' := fun c v => by
        simp only [map_smul,smul_comm _ c]
        exact integral_smul c _ }
    (∫ t, |γ t|) fun v => by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_mul_const]
      refine integral_congr_ae (.of_forall fun t => ?_)
      change ‖γ t • time R t v‖ = |γ t| * ‖v‖
      rw [norm_smul,Real.norm_eq_abs,(time R t).norm_map]

private theorem blend_energy (hU : Group (time R)) (hs : Strong (time R)) (hγ : Continuous γ)
    (cγ : HasCompactSupport γ) {v : H} (hv : v ∈ orbit (time R)) :
    energy (time R) (blend hs γ hγ cγ v) = blend hs γ hγ cγ (energy (time R) v) := by
  have hc (s : ℝ) : time R s (blend hs γ hγ cγ v) = blend hs γ hγ cγ (time R s v) := by
    change (time R s).toLinearIsometry.toContinuousLinearMap (∫ t, γ t • time R t v) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ (blend_integrable hs hγ cγ v)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    refine ((time R s).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower (γ t) _).trans (congrArg _ ?_)
    change time R s (time R t v) = time R t (time R s v)
    have h₁ := DFunLike.congr_fun (hU.add s t) v
    have h₂ := DFunLike.congr_fun (hU.add t s) v
    rw [add_comm] at h₂
    exact h₁.symm.trans h₂
  have hd : HasDerivAt (fun s => time R s v) (deriv (fun s => time R s v) 0) 0 :=
    ((mem_orbit.mp hv).differentiable (by simp) 0).hasDerivAt
  have h₁ := ((blend hs γ hγ cγ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  rw [energy,funext hc]
  have h₂ : deriv (fun s => blend hs γ hγ cγ (time R s v)) 0 =
      blend hs γ hγ cγ (deriv (fun s => time R s v) 0) := h₁.deriv
  rw [h₂,energy,map_smul]

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)) (hc : Clock (time R) heat)

/-- The comparison of the two orders of a smeared field. -/
private def gap (h : Fin 3 → Test) (Ω : H) (a s : ℝ) (Y : H →L[ℂ] H) : H :=
  (g.heated hR hT).op h (a + s) s (Y Ω) - heat a (Y ((g.heated hR hT).op h s (s + 1) Ω))

private theorem gap_moved (hΩ : ∀ t, time R t Ω = Ω) (ha : 0 ≤ a)
    (hq : 0 < q) (s t : ℝ) (hG : ContDiff ℝ ∞ fun u => pulseAt q (u + t))
    (cG : HasCompactSupport fun u => pulseAt q (u + t)) :
    gap g hR hT (window q hq) Ω a s (moved (time R) X t) =
      time R t (∫ p, ∑ k, (shutter (fun u => pulseAt q (u + t)) hG cG q hq k).toFun p •
        twist g X Ω a s k p) := by
  have : (volume : Measure (ℝ × ℂ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hadd (p : ℝ × ℂ) (v : H) : R (p + (t,0)) v = time R t (R p v) := by
    rw [add_comm]
    exact DFunLike.congr_fun (hR.add (t,0) p) v
  have hneg (p : ℝ × ℂ) (v : H) : R (-(p + (t,0))) (time R t v) = R (-p) v := by
    have h := DFunLike.congr_fun (hR.add (-(p + (t,0))) (t,0)) v
    rw [neg_add,neg_add_cancel_right] at h
    rw [neg_add]
    exact h.symm
  have htw (k : Fin 3) (p : ℝ × ℂ) : twist g (moved (time R) X t) Ω a s k (p + (t,0)) =
      time R t (twist g X Ω a s k p) := by
    have h₁ : moved (time R) X t Ω = time R t (X Ω) := by
      have h := moved_apply (U := time R) (X := X) t Ω
      rwa [hΩ] at h
    have h₂ : R (-(p + (t,0))) Ω = R (-p) Ω := by
      have h := hneg p Ω
      rwa [hΩ] at h
    have h₃ (w : H) : heat a (time R t w) = time R t (heat a w) := hT a ha (t,0) w
    rw [twist,h₁,hneg,h₂,hadd,hadd,moved_apply,h₃,← map_sub]
    rfl
  have hi : Integrable fun p => ∑ k, (shutter (fun u => pulseAt q (u + t)) hG cG q hq k).toFun p •
      twist g X Ω a s k p := integrable_finsetSum _ fun k _ =>
    ((shutter _ hG cG q hq k).smooth.continuous.smul (twist_continuous g hR X Ω a s k)).integrable_of_hasCompactSupport
      (shutter _ hG cG q hq k).compact.smul_right
  rw [gap,twist_smeared g hR hT,← integral_add_right_eq_self _ ((t,0) : ℝ × ℂ)]
  change _ = (time R t).toLinearIsometry.toContinuousLinearMap (∫ p, _)
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change ∑ k : Fin 3, (_ : H) = time R t (∑ k : Fin 3, (_ : H))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm (c : ℝ) (w : H) : time R t (c • w) = c • time R t w :=
    (time R t).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower c w
  rw [htw,hsm]
  congr 1
  fin_cases k
  · change pulseAt q (p.1 + t) * plateAt q (p.2 + 0) = pulseAt q (p.1 + t) * plateAt q p.2
    rw [add_zero]
  · rfl
  · rfl

/-- The current of the smooth average of a bounded operator with energy flux. -/
theorem current_average (hd : g.Conserved hR hT) (hg : g.Local net) (hO : Regions R net Ω A B)
    (hU : Group (time R)) (hs : Strong (time R)) (hΩ : ∀ t, time R t Ω = Ω)
    (hheat : ∀ a, 0 < a → heat a Ω = Ω) (hr : 0 < r) (hrq : r ≤ q) (hX : X ∈ A r)
    (hF : g.Flux X Ω q) (hγ : ContDiff ℝ ∞ γ) (cγ : HasCompactSupport γ)
    (zγ : ∀ t, γ t ≠ 0 → |t| ≤ q/8) (hm : smear hU hs X γ hγ.continuous cγ Ω ∈ orbit (time R)) :
    (g.heated hR hT).field hc (window q (hr.trans_le hrq)) ⟨_,hm⟩ =
      energy (time R) (smear hU hs X γ hγ.continuous cγ Ω) +
        smear hU hs X γ hγ.continuous cγ
          ((g.heated hR hT).field hc (window q (hr.trans_le hrq)) ⟨Ω,fixed_orbit hΩ⟩) := by
  have hq := hr.trans_le hrq
  let Y := smear hU hs X γ hγ.continuous cγ
  let h := window q hq
  have hYΩ : Y Ω = blend hs γ hγ.continuous cγ (X Ω) := by
    refine integral_congr_ae (.of_forall fun t => congrArg (γ t • ·) ?_)
    have h₁ := moved_apply (U := time R) (X := X) t Ω
    rwa [hΩ] at h₁
  suffices hz : ∀ a, 0 < a → heat a ((g.heated hR hT).field hc h ⟨Y Ω,hm⟩ -
      Y ((g.heated hR hT).field hc h ⟨Ω,fixed_orbit hΩ⟩)) = heat a (energy (time R) (Y Ω)) by
    have hu : (g.heated hR hT).field hc h ⟨Y Ω,hm⟩ - Y ((g.heated hR hT).field hc h ⟨Ω,fixed_orbit hΩ⟩) =
        energy (time R) (Y Ω) := by
      refine tendsto_nhds_unique (hc.strong _) ((hc.strong _).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (hz a ha).symm
    exact sub_eq_iff_eq_add.mp hu
  intro a ha
  let E := energy (time R) (heat a (X Ω))
  have hE : heat a (energy (time R) (Y Ω)) = blend hs γ hγ.continuous cγ E := by
    rw [← hc.commute a ha _ hm,hYΩ]
    have h₁ : heat a (blend hs γ hγ.continuous cγ (X Ω)) = blend hs γ hγ.continuous cγ (heat a (X Ω)) := by
      change heat a (∫ t, γ t • time R t (X Ω)) = _
      rw [← (heat a).integral_comp_comm (blend_integrable hs hγ.continuous cγ (X Ω))]
      refine integral_congr_ae (.of_forall fun t => ?_)
      exact ((heat a).map_smul_of_tower (γ t) _).trans (congrArg _ (hT a ha.le (t,0) (X Ω)))
    rw [h₁,blend_energy hU hs hγ.continuous cγ (hc.regular a ha _)]
  have hl₁ : Tendsto (fun s => gap g hR hT h Ω a s Y) (𝓝[>] 0)
      (𝓝 (heat a ((g.heated hR hT).field hc h ⟨Y Ω,hm⟩ - Y ((g.heated hR hT).field hc h ⟨Ω,fixed_orbit hΩ⟩)))) := by
    rw [map_sub]
    refine ((g.heated hR hT).heat_field hc h ha ⟨Y Ω,hm⟩).sub ?_
    have h₁ := ((heat a ∘L Y).continuous.tendsto _).comp ((g.heated hR hT).field_tendsto hc h ⟨Ω,fixed_orbit hΩ⟩)
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    have h₂ := DFunLike.congr_fun ((g.heated hR hT).right h hs' hs' zero_le_one) Ω
    change (g.heated hR hT).op h s s (heat 1 Ω) = _ at h₂
    rw [hheat 1 one_pos,add_comm 1 s] at h₂
    exact congrArg (heat a ∘L Y) h₂
  have hlin (s : ℝ) : gap g hR hT h Ω a s Y = ∫ t, γ t • gap g hR hT h Ω a s (moved (time R) X t) := by
    have i₁ := hU.smear_integrable hs X hγ.continuous cγ Ω
    have i₂ := hU.smear_integrable hs X hγ.continuous cγ ((g.heated hR hT).op h s (s + 1) Ω)
    change (g.heated hR hT).op h (a + s) s (∫ t, _) - heat a (∫ t, _) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ i₁,← ContinuousLinearMap.integral_comp_comm _ i₂,
      ← integral_sub (ContinuousLinearMap.integrable_comp _ i₁) (ContinuousLinearMap.integrable_comp _ i₂)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    change ((g.heated hR hT).op h (a + s) s (γ t • _) - heat a (γ t • _) : H) = γ t • (_ - _)
    rw [ContinuousLinearMap.map_smul_of_tower,ContinuousLinearMap.map_smul_of_tower,smul_sub]
  have hbound (t : ℝ) : ∫ u, |pulseAt q (u + t)| ≤ 1 := by
    rw [integral_add_right_eq_self (fun u => |pulseAt q u|) t,pulseAt_abs hq]
  obtain ⟨C,δ,hC,hδ,hf⟩ := shutter_flux g hR hT hd hg hO (hheat 1 one_pos) hr hrq hX ha 1
  have hl₂ : Tendsto (fun s => gap g hR hT h Ω a s Y) (𝓝[>] 0) (𝓝 (blend hs γ hγ.continuous cγ E)) := by
    let N := ∫ t, |γ t|
    let e (s : ℝ) := N * (C * s + ‖(∫ y, plateAt q y • twist g X Ω a s 0 (0,y)) - E‖)
    have he : Tendsto e (𝓝[>] 0) (𝓝 0) := by
      have h₁ : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
        have h₂ : Continuous fun s : ℝ => C * s := continuous_const.mul continuous_id
        simpa only [mul_zero] using (h₂.tendsto 0).mono_left nhdsWithin_le_nhds
      have h₃ := (h₁.add (tendsto_iff_norm_sub_tendsto_zero.mp (hF a ha))).const_mul N
      simpa only [add_zero,mul_zero] using h₃
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he)
    filter_upwards [Ioc_mem_nhdsGT hδ] with s hs'
    have i₁ : Integrable fun t => γ t • gap g hR hT h Ω a s (moved (time R) X t) := by
      refine Continuous.integrable_of_hasCompactSupport (hγ.continuous.smul ?_) cγ.smul_right
      exact (((g.heated hR hT).op h (a + s) s).continuous.comp (hU.moved_continuous hs X Ω)).sub
        ((heat a).continuous.comp (hU.moved_continuous hs X _))
    have i₂ := blend_integrable hs hγ.continuous cγ E
    rw [hlin]
    change ‖(∫ t, γ t • gap g hR hT h Ω a s (moved (time R) X t)) - ∫ t, γ t • time R t E‖ ≤ e s
    rw [← integral_sub i₁ i₂]
    refine (norm_integral_le_of_norm_le ((hγ.continuous.integrable_of_hasCompactSupport cγ).abs.mul_const
      (C * s + ‖(∫ y, plateAt q y • twist g X Ω a s 0 (0,y)) - E‖)) (.of_forall fun t => ?_)).trans_eq
        (integral_mul_const _ _)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    by_cases ht : γ t = 0
    · rw [ht,abs_zero,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hG : ContDiff ℝ ∞ fun u => pulseAt q (u + t) := (pulseAt_smooth q).comp (contDiff_id.add contDiff_const)
    have cG : HasCompactSupport fun u => pulseAt q (u + t) :=
      (pulseAt_compact hq).comp_homeomorph (Homeomorph.addRight t)
    have h₁ := hf s hs' _ hG cG (fun u hu => pulseAt_zero hq (by
      have h₂ := zγ t ht
      have h₃ := abs_sub (u + t) t
      rw [add_sub_cancel_right] at h₃
      linarith)) (by rw [integral_add_right_eq_self (pulseAt q) t,pulseAt_mass hq]) (hbound t)
    rw [gap_moved g hR hT hΩ ha.le hq s t hG cG,← map_sub,(time R t).norm_map]
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (∫ p, ∑ k, (shutter (fun u => pulseAt q (u + t)) hG cG q hq k).toFun p •
      twist g X Ω a s k p) (∫ y, plateAt q y • twist g X Ω a s 0 (0,y)) E
    linarith
  exact (tendsto_nhds_unique hl₁ hl₂).trans hE.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
