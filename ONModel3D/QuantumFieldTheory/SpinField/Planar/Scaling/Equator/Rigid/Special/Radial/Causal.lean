module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Exchange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! A smeared field commutes with an operator which, seen from every point of
the support of the tests, belongs to a plane region at a positive distance.
The two orders are compared with a small heat factor in between. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {κ : Type*} [Fintype κ]
    {net : Set ℂ → VonNeumannAlgebra H} {h : κ → Test} {X : H →L[ℂ] H} {L : ℝ}

/-- The point fields are hermitian. -/
def Germ.Real (g : Germ R heat κ) : Prop :=
  ∀ k a b, 0 < a → 0 < b → ∀ v w, ⟪v,g.op k a b w⟫_ℂ = ⟪g.op k b a v,w⟫_ℂ

/-- The two orders of a point field at the origin and an operator of a plane
region at distance L differ by at most the heat between them. -/
def Germ.Local (g : Germ R heat κ) (net : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ k, ∀ L > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Set ℂ, IsOpen D → (∀ y ∈ D, L ≤ ‖y‖) →
    ∀ B ∈ net D, ∀ a ≥ L, ∀ c ≥ L, ∀ s ∈ Ioc (0:ℝ) L,
      ‖g.op k (a + s) s * B * heat c - heat a * B * g.op k s (s + c)‖ ≤ C * s * ‖B‖

/-- The operator lies at distance L from the field at every point of the support. -/
def Away (R : ℝ × ℂ → Motion H) (net : Set ℂ → VonNeumannAlgebra H) (L : ℝ) (h : κ → Test)
    (X : H →L[ℂ] H) : Prop :=
  ∀ k p, (h k).toFun p ≠ 0 → ∃ D : Set ℂ, IsOpen D ∧ (∀ y ∈ D, L ≤ ‖y‖) ∧
    (R (-p)).conjStarAlgEquiv X ∈ net D

omit [CompleteSpace H] in
theorem Shift.symm (hR : Shift R) (p : ℝ × ℂ) (v : H) : (R (-p)).symm v = R p v := by
  refine (R (-p)).symm_apply_eq.mpr ?_
  have := DFunLike.congr_fun (hR.add (-p) p) v
  rw [neg_add_cancel,hR.zero] at this
  exact this

omit [Fintype κ] in
theorem Away.adjoint (hX : Away R net L h X) : Away R net L h X.adjoint := by
  intro k p hp
  obtain ⟨D,ho,hd,hm⟩ := hX k p hp
  refine ⟨D,ho,hd,?_⟩
  change (R (-p)).conjStarAlgEquiv (star X) ∈ net D
  rw [map_star]
  exact star_mem hm

variable (g : Germ R heat κ) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))

private theorem compare (hg : g.Local net) (hL : 0 < L) (hX : Away R net L h X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≥ L, ∀ c ≥ L, ∀ s ∈ Ioc (0:ℝ) L, ∀ v,
      ‖(g.heated hR hT).op h (a + s) s (X (heat c v)) -
        heat a (X ((g.heated hR hT).op h s (s + c) v))‖ ≤ C * s * ‖v‖ := by
  choose C hC hb using fun k => hg k L hL
  refine ⟨∑ k, C k * ‖X‖ * ∫ p, |(h k).toFun p|,Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hC k) (norm_nonneg _)) (integral_nonneg fun _ => abs_nonneg _),
    fun a ha c hc s hs v => ?_⟩
  have ha' : 0 ≤ a := hL.le.trans ha
  have hc' : 0 ≤ c := hL.le.trans hc
  let S := heat a ∘L X
  let f₁ := slice R (fun k => g.op k (a + s) s) h (X (heat c v))
  let f₂ := slice R (fun k => g.op k s (s + c)) h v
  have h₁ : Integrable f₁ := slice_integrable hR _ h _
  have h₂ : Integrable f₂ := slice_integrable hR _ h _
  have he : (g.heated hR hT).op h (a + s) s (X (heat c v)) -
      heat a (X ((g.heated hR hT).op h s (s + c) v)) = ∫ p, (f₁ p - S (f₂ p)) := by
    rw [integral_sub h₁ (S.integrable_comp h₂),S.integral_comp_comm h₂]
    rfl
  rw [he]
  have hi (k : κ) : Integrable fun p => C k * s * ‖X‖ * |(h k).toFun p| * ‖v‖ :=
    (((h k).smooth.continuous.abs.integrable_of_hasCompactSupport (h k).compact.abs).const_mul _).mul_const _
  refine (norm_integral_le_of_norm_le (integrable_finsetSum Finset.univ fun k _ => hi k)
    (.of_forall fun p => ?_)).trans_eq ?_
  · have hs' : S (f₂ p) = ∑ k, (h k).toFun p • S (R p (g.op k s (s + c) (R (-p) v))) := by
      change S (∑ k, _) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => S.map_smul_of_tower _ _
    rw [hs']
    change ‖(∑ k, _) - ∑ k, _‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    by_cases hp : (h k).toFun p = 0
    · rw [hp,abs_zero,zero_mul,mul_zero,zero_mul]
    obtain ⟨D,ho,hd,hm⟩ := hX k p hp
    let B := (R (-p)).conjStarAlgEquiv X
    have hB (w : H) : X (R p w) = R p (B w) := by
      have h₃ : B w = R (-p) (X (R p w)) := by
        change (R (-p)).conjStarAlgEquiv X w = _
        rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hR.symm]
      rw [h₃]
      exact ((hR.symm p _).symm.trans ((R (-p)).symm_apply_apply _)).symm
    have hB' : R (-p) (X (heat c v)) = B (heat c (R (-p) v)) := by
      rw [hT c hc']
      change _ = (R (-p)).conjStarAlgEquiv X (R (-p) (heat c v))
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    have h₄ : R p (g.op k (a + s) s (R (-p) (X (heat c v)))) - S (R p (g.op k s (s + c) (R (-p) v))) =
        R p ((g.op k (a + s) s * B * heat c - heat a * B * g.op k s (s + c)) (R (-p) v)) := by
      change _ - heat a (X (R p _)) = R p (g.op k (a + s) s (B (heat c (R (-p) v))) -
        heat a (B (g.op k s (s + c) (R (-p) v))))
      rw [hB',hB,hT a ha',map_sub]
    have hn : ‖B‖ = ‖X‖ := StarAlgEquiv.norm_map (R (-p)).conjStarAlgEquiv X
    rw [h₄,(R p).norm_map]
    have h₅ := hb k D ho hd B hm a ha c hc s hs
    rw [hn] at h₅
    calc
      _ ≤ |(h k).toFun p| * (C k * s * ‖X‖ * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm _ _)).trans ?_) (abs_nonneg _)
        rw [(R (-p)).norm_map]
        exact mul_le_mul_of_nonneg_right h₅ (norm_nonneg _)
      _ = _ := by ring
  · rw [integral_finsetSum _ fun k _ => hi k,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const,integral_const_mul]
    ring

omit hT in
private theorem smeared_inner (B : κ → H →L[ℂ] H) (h : κ → Test) (v w : H) :
    ⟪v,smeared hR B h w⟫_ℂ =
      ∫ p, ∑ k, ((h k).toFun p : ℂ) * ⟪R (-p) v,B k (R (-p) w)⟫_ℂ := by
  change innerSL ℂ v (∫ p, slice R B h w p) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (slice_integrable hR B h w)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change ⟪v,∑ k, _⟫_ℂ = _
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.coe_smul,inner_smul_right]
  congr 1
  rw [← (R (-p)).inner_map_map v]
  congr 1
  exact (congrArg (R (-p)) (hR.symm p _).symm).trans ((R (-p)).apply_symm_apply _)

omit hT in
private theorem smeared_real {B : κ → H →L[ℂ] H} (hB : ∀ k v w, ⟪v,B k w⟫_ℂ = ⟪B k v,w⟫_ℂ)
    (h : κ → Test) (v w : H) : ⟪v,smeared hR B h w⟫_ℂ = ⟪smeared hR B h v,w⟫_ℂ := by
  rw [← inner_conj_symm (smeared hR B h v) w,smeared_inner,smeared_inner,← integral_conj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change _ = (starRingEnd ℂ) (∑ k, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,Complex.conj_ofReal,inner_conj_symm,hB]

theorem heated_real (hg : g.Real) (h : κ → Test) (a : ℝ) (ha : 0 < a) (v w : H) :
    ⟪v,(g.heated hR hT).op h a a w⟫_ℂ = ⟪(g.heated hR hT).op h a a v,w⟫_ℂ :=
  smeared_real hR (fun k v w => hg k a a ha ha v w) h v w

/-- A smeared field commutes with an operator away from the support of the tests. -/
theorem field_away (hc : Clock (time R) heat) (hg : g.Local net) (hr : g.Real)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hL : 0 < L) (hX : Away R net L h X) (h₁ : ∀ v ∈ orbit (time R), X v ∈ orbit (time R))
    (h₂ : ∀ v ∈ orbit (time R), X.adjoint v ∈ orbit (time R)) (v : orbit (time R)) :
    (g.heated hR hT).field hc h ⟨X v,h₁ _ v.property⟩ = X ((g.heated hR hT).field hc h v) := by
  have he : X.adjoint.adjoint = X := ContinuousLinearMap.adjoint_adjoint X
  have h₃ : ∀ v ∈ orbit (time R), X.adjoint.adjoint v ∈ orbit (time R) := by rwa [he]
  have hx := (g.heated hR hT).exchange hc h (Y := X.adjoint) (heated_real g hR hT hr h) h₂ h₃ hsym
    (fun a c ha hc' v => ?_) v
  · have h₄ : (⟨X v,h₁ _ v.property⟩ : orbit (time R)) = ⟨X.adjoint.adjoint v,h₃ _ v.property⟩ :=
      Subtype.ext (DFunLike.congr_fun he v.val).symm
    rw [h₄,hx,he]
  · let M := min L (min a c)
    have hM : 0 < M := lt_min hL (lt_min ha hc')
    have hX' : Away R net M h X.adjoint := by
      intro k p hp
      obtain ⟨D,ho,hd,hm⟩ := hX.adjoint k p hp
      exact ⟨D,ho,fun y hy => (min_le_left _ _).trans (hd y hy),hm⟩
    obtain ⟨C,_,hb⟩ := compare g hR hT hg hM hX'
    have hl : Tendsto (fun s : ℝ => C * s * ‖v‖) (𝓝[>] 0) (𝓝 0) := by
      have h₅ : Continuous fun s : ℝ => C * s * ‖v‖ := by fun_prop
      simpa only [mul_zero,zero_mul] using (h₅.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [Ioc_mem_nhdsGT hM] with s hs
    exact hb a ((min_le_right _ _).trans (min_le_left _ _)) c
      ((min_le_right _ _).trans (min_le_right _ _)) s hs v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
