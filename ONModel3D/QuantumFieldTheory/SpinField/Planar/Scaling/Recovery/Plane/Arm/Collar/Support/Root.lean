module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Support.Commute

/-! A self-adjoint compression that commutes with events and fixes the root
fixes every function supported on the event of the true law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index)
open Product (cut cut_ae)
open scoped InnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {V : Ultrafilter Index}
    {X Y : Set ℂ} {hd : Disjoint X Y} (J : Joint ρ π G a U μ V hd)

local notation "K" => Light.Ultra.Space V Light.Wave.Layer

theorem cut_symm {Ω : Type*} [MeasurableSpace Ω] {q : Measure Ω} {s : Set Ω} (hs : MeasurableSet s)
    (x y : Lp ℂ 2 q) : ⟪cut q s hs x,y⟫_ℂ = ⟪x,cut q s hs y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,Product.cut_adjoint]

theorem Joint.compress_symm {A : K →L[ℂ] K} (hA : IsSelfAdjoint A) (x y : J.q.space) :
    ⟪x,J.compress A y⟫_ℂ = ⟪J.compress A x,y⟫_ℂ := by
  rw [J.compress_inner,← inner_conj_symm (J.compress A x),J.compress_inner,inner_conj_symm,
    ← ContinuousLinearMap.adjoint_inner_left,hA.adjoint_eq]

/-- The square-integrable root as a vector. -/
def Joint.root : J.q.space := J.root_memLp.toLp _

theorem Joint.event_measurable : MeasurableSet J.q.event := J.q.measurable

theorem Joint.root_off : cut J.q.law J.q.eventᶜ J.event_measurable.compl J.root = 0 := by
  apply Lp.ext
  filter_upwards [cut_ae J.q.law _ J.event_measurable.compl J.root,J.root_memLp.coeFn_toLp,
    Lp.coeFn_zero ℂ 2 J.q.law] with z h₁ h₂ h₃
  rw [h₁,h₃]
  by_cases h : z ∈ J.q.eventᶜ
  · rw [Set.indicator_of_mem h]
    refine h₂.trans ?_
    have hz : J.k z = 0 := le_antisymm (not_lt.mp h) (J.nonneg z)
    simp [hz]
  · rw [Set.indicator_of_notMem h]
    rfl

/-- A compression fixing the root fixes every function supported on the event. -/
theorem Joint.fixed {T : J.q.space →L[ℂ] J.q.space} (hT : ∀ x y, ⟪x,T y⟫_ℂ = ⟪T x,y⟫_ℂ)
    (hc : ∀ s hs, Commute T (cut J.q.law s hs)) (hk : T J.root = J.root) {f : J.q.space}
    (hf : ∀ᵐ z ∂J.q.law, z ∉ J.q.event → f z = 0) : T f = f := by
  have hcut (s) (hs : MeasurableSet s) (x : J.q.space) :
      T (cut J.q.law s hs x) = cut J.q.law s hs (T x) := congrArg (fun S => S x) (hc s hs).eq
  let d := f - T f
  have horth (s) (hs : MeasurableSet s) : ⟪cut J.q.law s hs J.root,d⟫_ℂ = 0 := by
    rw [inner_sub_right,hT,hcut,hk,sub_self]
  have hint : Integrable (fun z => (starRingEnd ℂ) (J.root z) * d z) J.q.law := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) J.root d
  have hzero : (fun z => (starRingEnd ℂ) (J.root z) * d z) =ᵐ[J.q.law] 0 := by
    refine hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
    rw [← horth s hs,L2.inner_def,← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [cut_ae J.q.law s hs J.root] with z hz
    rw [hz,RCLike.inner_apply']
    by_cases h : z ∈ s <;> simp [h]
  have hoff : cut J.q.law J.q.eventᶜ J.event_measurable.compl d = 0 := by
    have hf' : cut J.q.law J.q.eventᶜ J.event_measurable.compl f = 0 := by
      apply Lp.ext
      filter_upwards [cut_ae J.q.law _ J.event_measurable.compl f,hf,Lp.coeFn_zero ℂ 2 J.q.law]
        with z h₁ h₂ h₃
      rw [h₁,h₃]
      by_cases h : z ∈ J.q.eventᶜ
      · rw [Set.indicator_of_mem h]
        exact h₂ h
      · rw [Set.indicator_of_notMem h]
        rfl
    rw [map_sub,← hcut,hf',map_zero,sub_zero]
  have hd0 : d = 0 := by
    apply Lp.ext
    have hoff' := (cut_ae J.q.law _ J.event_measurable.compl d).symm.trans
      ((Lp.ext_iff.mp hoff).trans (Lp.coeFn_zero ℂ 2 J.q.law))
    filter_upwards [hzero,hoff',J.root_memLp.coeFn_toLp,Lp.coeFn_zero ℂ 2 J.q.law] with z h₁ h₂ h₃ h₄
    rw [h₄]
    by_cases h : z ∈ J.q.event
    · have hr : J.root z = (J.k z : ℂ) := h₃
      have hz : (starRingEnd ℂ) (J.root z) ≠ 0 := by
        rw [hr,Complex.conj_ofReal]
        exact Complex.ofReal_ne_zero.mpr (show 0 < J.k z from h).ne'
      exact (mul_eq_zero.mp h₁).resolve_left hz
    · have h' : z ∈ J.q.eventᶜ := h
      rwa [Set.indicator_of_mem h'] at h₂
  exact (sub_eq_zero.mp hd0).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
