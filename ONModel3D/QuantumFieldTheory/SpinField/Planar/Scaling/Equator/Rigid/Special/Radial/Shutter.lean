module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plane
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A narrow time profile reads the flux at time zero. Every time profile of
mass one therefore reads the energy in the limit of small heat. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {X : H →L[ℂ] H} {a r q : ℝ}

theorem pulseAt_abs {ε : ℝ} (hε : 0 < ε) : ∫ t, |pulseAt ε t| = 1 := by
  rw [← pulseAt_mass hε]
  refine integral_congr_ae (.of_forall fun t => abs_of_nonneg ?_)
  exact mul_nonneg (inv_nonneg.mpr hε.le) (pulse.nonneg_normed _)

omit [CompleteSpace H] in
/-- A narrow profile reads a continuous function at time zero. -/
private theorem narrow {F : ℝ × ℂ → H} (hF : Continuous F) (hq : 0 < q) :
    Tendsto (fun ε => ∫ p : ℝ × ℂ, (pulseAt ε p.1 * plateAt q p.2) • F p) (𝓝[>] 0)
      (𝓝 (∫ y, plateAt q y • F (0,y))) := by
  let K := Metric.closedBall (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) (5*q)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hu := hK.uniformContinuousOn_of_continuous hF.continuousOn
  have iq : Integrable (plateAt q) :=
    (plateAt_smooth q).continuous.integrable_of_hasCompactSupport (plateAt_compact hq)
  let N := ∫ y, |plateAt q y|
  have hN : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (η/(N+1)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ε hε
  have hε₀ : 0 < ε := hε.1
  have hεδ : ε < δ := hε.2.trans_le (min_le_left _ _)
  have hε₁ : ε < 1 := hε.2.trans_le (min_le_right _ _)
  have ie : Integrable (pulseAt ε) :=
    (pulseAt_smooth ε).continuous.integrable_of_hasCompactSupport (pulseAt_compact hε₀)
  have hc : HasCompactSupport fun p : ℝ × ℂ => pulseAt ε p.1 * plateAt q p.2 :=
    (Test.prod (pulseAt ε) (plateAt q) (pulseAt_smooth ε) (plateAt_smooth q)
      (pulseAt_compact hε₀) (plateAt_compact hq)).compact
  have hcont : Continuous fun p : ℝ × ℂ => pulseAt ε p.1 * plateAt q p.2 :=
    ((pulseAt_smooth ε).continuous.comp continuous_fst).mul ((plateAt_smooth q).continuous.comp continuous_snd)
  have hF₀ : Continuous fun p : ℝ × ℂ => F (0,p.2) := hF.comp (continuous_const.prodMk continuous_snd)
  have h₁ : ∫ y, plateAt q y • F (0,y) =
      ∫ p : ℝ × ℂ, (pulseAt ε p.1 * plateAt q p.2) • F (0,p.2) := by
    have hprod : ∫ p : ℝ × ℂ, pulseAt ε p.1 • (plateAt q p.2 • F (0,p.2)) =
        (∫ t, pulseAt ε t) • ∫ y, plateAt q y • F (0,y) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_smul (pulseAt ε) fun y => plateAt q y • F (0,y)
    rw [pulseAt_mass hε₀,one_smul] at hprod
    rw [← hprod]
    exact integral_congr_ae (.of_forall fun p => (mul_smul _ _ _).symm)
  have i₁ : Integrable fun p : ℝ × ℂ => (pulseAt ε p.1 * plateAt q p.2) • F p :=
    (hcont.smul hF).integrable_of_hasCompactSupport hc.smul_right
  have i₂ : Integrable fun p : ℝ × ℂ => (pulseAt ε p.1 * plateAt q p.2) • F (0,p.2) :=
    (hcont.smul hF₀).integrable_of_hasCompactSupport hc.smul_right
  rw [h₁,dist_eq_norm,← integral_sub i₁ i₂]
  have hi : Integrable fun p : ℝ × ℂ => |pulseAt ε p.1| * |plateAt q p.2| := by
    rw [Measure.volume_eq_prod]
    exact ie.abs.mul_prod iq.abs
  refine (norm_integral_le_of_norm_le (hi.mul_const (η/(N+1))) (.of_forall fun p => ?_)).trans_lt ?_
  · rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_mul]
    by_cases hz : pulseAt ε p.1 * plateAt q p.2 = 0
    · rw [← abs_mul,hz,abs_zero,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht : |p.1| ≤ ε/8 := by
      by_contra hn
      exact hz (by rw [pulseAt_zero hε₀ (not_le.mp hn).le,zero_mul])
    have hy : ‖p.2‖ ≤ 5*q := by
      by_contra hn
      exact hz (by rw [plateAt_zero hq (not_le.mp hn).le,mul_zero])
    have hm (t : ℝ) (h : |t| ≤ 1) : (t,p.2) ∈ K :=
      ⟨by rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero],by rwa [mem_closedBall_zero_iff]⟩
    rw [← dist_eq_norm]
    refine (hd p (hm p.1 (by linarith)) (0,p.2) (hm 0 (by simp)) ?_).le
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,sub_zero]
    linarith
  · have hm : ∫ p : ℝ × ℂ, |pulseAt ε p.1| * |plateAt q p.2| = N := by
      rw [Measure.volume_eq_prod]
      have h := integral_prod_mul (μ := volume) (ν := volume) (fun t => |pulseAt ε t|) fun y : ℂ => |plateAt q y|
      rw [h,pulseAt_abs hε₀,one_mul]
    rw [integral_mul_const,hm,mul_div_assoc',div_lt_iff₀ (by positivity)]
    nlinarith

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))

omit [CompleteSpace H] in
private theorem shutter_apply (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (cG : HasCompactSupport G) (hq : 0 < q)
    (s : ℝ) : (∫ p, ∑ k, (shutter G hG cG q hq k).toFun p • twist g X Ω a s k p) =
      ∫ p : ℝ × ℂ, (G p.1 * plateAt q p.2) • twist g X Ω a s 0 p := by
  refine integral_congr_ae (.of_forall fun p => ?_)
  change ∑ k, (shutter G hG cG q hq k).toFun p • twist g X Ω a s k p = _
  rw [Fin.sum_univ_three]
  change (G p.1 * plateAt q p.2) • _ + (0:ℝ) • _ + (0:ℝ) • _ = _
  rw [zero_smul,zero_smul,add_zero,add_zero]

/-- Every time profile of mass one reads the flux at time zero up to the heat s,
with one constant for all profiles with a common bound of the mass. -/
theorem shutter_flux (hd : g.Conserved hR hT) (hg : g.Local net) (hO : Regions R net Ω A B)
    (hΩ : heat 1 Ω = Ω) (hr : 0 < r) (hrq : r ≤ q) (hX : X ∈ A r) (ha : 0 < a) (M : ℝ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ s ∈ Ioc (0:ℝ) δ, ∀ (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
      (cG : HasCompactSupport G), (∀ t, q/4 ≤ |t| → G t = 0) → ∫ t, G t = 1 → ∫ t, |G t| ≤ M →
      ‖(∫ p, ∑ k, (shutter G hG cG q (hr.trans_le hrq) k).toFun p • twist g X Ω a s k p) -
        ∫ y, plateAt q y • twist g X Ω a s 0 (0,y)‖ ≤ C * s := by
  have hq := hr.trans_le hrq
  obtain ⟨C,δ,hC,hδ,h⟩ := shutter_compare g hR hT hd hg hO hΩ hr hrq hX ha (max M 1)
  refine ⟨C,δ,hC,hδ,fun s hs G hG cG zG mG bG => ?_⟩
  have hl := (narrow (twist_continuous g hR X Ω a s 0) hq).const_sub
    (∫ p, ∑ k, (shutter G hG cG q hq k).toFun p • twist g X Ω a s k p)
  refine le_of_tendsto hl.norm ?_
  filter_upwards [Ioo_mem_nhdsGT hq] with ε hε
  have h₁ := h s hs G (pulseAt ε) hG (pulseAt_smooth ε) cG (pulseAt_compact hε.1) zG
    (fun t ht => pulseAt_zero hε.1 (by linarith [hε.2])) mG (pulseAt_mass hε.1)
    (bG.trans (le_max_left _ _)) ((pulseAt_abs hε.1).le.trans (le_max_right _ _))
  rwa [shutter_apply g (pulseAt ε)] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
