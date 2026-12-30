module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Smooth
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A field which is only known between two heat factors has a value on every
smooth vector. The heat factors are removed along the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H} {A : ℝ → H →L[ℂ] H} {v w : H}

/-- The positive generator on smooth vectors. -/
def energy (U : ℝ → Motion H) (v : H) : H := (-Complex.I) • deriv (fun t => U t v) 0

/-- The heat semigroup of a group of motions with positive energy. -/
structure Clock (U : ℝ → Motion H) (heat : ℝ → H →L[ℂ] H) : Prop where
  add : ∀ a b, 0 ≤ a → 0 ≤ b → heat (a + b) = heat a * heat b
  contract : ∀ a, 0 ≤ a → ‖heat a‖ ≤ 1
  strong : ∀ v, Tendsto (fun a => heat a v) (𝓝[>] 0) (𝓝 v)
  regular : ∀ a, 0 < a → ∀ v, heat a v ∈ orbit U
  derivative : ∀ a, 0 < a → ∀ v ∈ orbit U,
    HasDerivAt (fun s => heat s v) (-heat a (energy U v)) a
  stable : ∀ v ∈ orbit U, energy U v ∈ orbit U
  commute : ∀ a, 0 < a → ∀ v ∈ orbit U, energy U (heat a v) = heat a (energy U v)

/-- Fields with time derivatives, known between two positive heat factors. -/
structure Heated (U : ℝ → Motion H) (heat : ℝ → H →L[ℂ] H) (J : Type*) where
  dot : J → J
  op : J → ℝ → ℝ → H →L[ℂ] H
  left : ∀ h {a b c}, 0 < a → 0 < b → 0 ≤ c → heat c * op h a b = op h (c + a) b
  right : ∀ h {a b c}, 0 < a → 0 < b → 0 ≤ c → op h a b * heat c = op h a (c + b)
  order : ℕ
  bound : ∀ h, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ‖op h a a‖ ≤ C * a^(-(order:ℝ))
  moving : ∀ h {a b}, 0 < a → 0 < b → ∀ v ∈ orbit U,
    energy U (op h a b v) = op h a b (energy U v) - Complex.I • op (dot h) a b v

private theorem product {z : ℝ → H} {z' a : H} {s C : ℝ} (hC : ∀ᶠ r in 𝓝 s, ‖A r‖ ≤ C)
    (hA : HasDerivAt (fun r => A r (z s)) a s) (hc : ContinuousAt (fun r => A r z') s)
    (hz : HasDerivAt z z' s) : HasDerivAt (fun r => A r (z r)) (a + A s z') s := by
  rw [hasDerivAt_iff_tendsto_slope] at hA hz ⊢
  have h₁ : Tendsto (fun r => A r (slope z s r)) (𝓝[≠] s) (𝓝 (A s z')) := by
    have h₂ : Tendsto (fun r => A r (slope z s r) - A r z') (𝓝[≠] s) (𝓝 0) := by
      have hn := (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul C
      rw [mul_zero] at hn
      refine squeeze_zero_norm' ?_ hn
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds] with r hr
      rw [← map_sub]
      exact ((A r).le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    simpa only [sub_add_cancel,zero_add] using h₂.add (hc.tendsto.mono_left nhdsWithin_le_nhds)
  refine (hA.add h₁).congr fun r => ?_
  simp only [slope_def_module,ContinuousLinearMap.map_smul_of_tower,map_sub]
  module

namespace Heated

variable {J : Type*} (Φ : Heated U heat J) (hc : Clock U heat)
include hc

/-- The derivative along the diagonal stays in the same family of functions. -/
private theorem diagonal (h : J) (hv : v ∈ orbit U) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => Φ.op h r r v)
      ((-2:ℂ) • Φ.op h s s (energy U v) + Complex.I • Φ.op (Φ.dot h) s s v) s := by
  have hr : 0 < s/2 := half_pos hs
  have hd : 0 < s - s/2 := by linarith
  let z (x : ℝ) := Φ.op h (s/2) (s/2) (heat (x - s/2) v)
  have hsub : HasDerivAt (fun x : ℝ => x - s/2) 1 s := (hasDerivAt_id' s).sub_const _
  have hz : HasDerivAt z (Φ.op h (s/2) (s/2) (-heat (s - s/2) (energy U v))) s := by
    have h₁ := (hc.derivative _ hd v hv).scomp s hsub
    rw [one_smul] at h₁
    exact ((Φ.op h (s/2) (s/2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h₁
  have hzs : z s ∈ orbit U := by
    have he : z s = heat (s/4) (Φ.op h (s/4) (s/2) (heat (s - s/2) v)) := by
      have hl := Φ.left h (a := s/4) (b := s/2) (c := s/4) (by linarith) hr (by linarith)
      rw [show s/4 + s/4 = s/2 by ring] at hl
      exact (DFunLike.congr_fun hl _).symm
    rw [he]
    exact hc.regular _ (by linarith) _
  have hA : HasDerivAt (fun x => heat (x - s/2) (z s)) (-heat (s - s/2) (energy U (z s))) s := by
    have h₁ := (hc.derivative _ hd (z s) hzs).scomp s hsub
    rwa [one_smul] at h₁
  have hcont : ContinuousAt (fun x => heat (x - s/2)
      (Φ.op h (s/2) (s/2) (-heat (s - s/2) (energy U v)))) s := by
    have hreg : Φ.op h (s/2) (s/2) (-heat (s - s/2) (energy U v)) ∈ orbit U := by
      have hl := Φ.left h (a := s/4) (b := s/2) (c := s/4) (by linarith) hr (by linarith)
      rw [show s/4 + s/4 = s/2 by ring] at hl
      rw [← hl]
      exact hc.regular _ (by linarith) _
    exact ((hc.derivative _ hd _ hreg).scomp s hsub).continuousAt
  have hC : ∀ᶠ x in 𝓝 s, ‖heat (x - s/2)‖ ≤ 1 := by
    filter_upwards [lt_mem_nhds (show s/2 < s by linarith)] with x hx
    exact hc.contract _ (by linarith)
  have hp := product hC hA hcont hz
  have hdiag {x : ℝ} (hx : s/2 < x) (g : J) (y : H) :
      heat (x - s/2) (Φ.op g (s/2) (s/2) (heat (x - s/2) y)) = Φ.op g x x y := by
    have h₁ := DFunLike.congr_fun (Φ.right g hr hr (sub_nonneg.mpr hx.le)) y
    have h₂ := DFunLike.congr_fun (Φ.left g (b := x) hr (hr.trans hx) (sub_nonneg.mpr hx.le)) y
    rw [sub_add_cancel] at h₁ h₂
    exact (congrArg (heat (x - s/2)) h₁).trans h₂
  have hreg : heat (s - s/2) v ∈ orbit U := hc.regular _ hd v
  have hcomm : energy U (heat (s - s/2) v) = heat (s - s/2) (energy U v) :=
    hc.commute _ hd v hv
  have hval : -heat (s - s/2) (energy U (z s)) +
      heat (s - s/2) (Φ.op h (s/2) (s/2) (-heat (s - s/2) (energy U v))) =
      (-2:ℂ) • Φ.op h s s (energy U v) + Complex.I • Φ.op (Φ.dot h) s s v := by
    have hsx : s/2 < s := by linarith
    rw [Φ.moving h hr hr _ hreg,hcomm,map_sub,map_neg,map_neg,map_smul,hdiag hsx,hdiag hsx]
    module
  rw [hval] at hp
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show s/2 < s by linarith)] with x hx
  exact (hdiag hx h v).symm

/-- The functions obtained from the fields along the diagonal. -/
private def family : Submodule ℂ (ℝ → H) :=
  Submodule.span ℂ {F | ∃ h : J, ∃ v ∈ orbit U, F = fun s => Φ.op h s s v}

omit hc in
private theorem family_mem (h : J) (hv : v ∈ orbit U) : (fun s => Φ.op h s s v) ∈ Φ.family :=
  Submodule.subset_span ⟨h,v,hv,rfl⟩

private theorem family_closed : Closed (Φ.family : Set (ℝ → H)) := by
  intro F hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨h,v,hv,rfl⟩ := hF
    refine ⟨(-2:ℂ) • (fun s => Φ.op h s s (energy U v)) + Complex.I • fun s => Φ.op (Φ.dot h) s s v,
      add_mem (Submodule.smul_mem _ _ (Φ.family_mem h (hc.stable v hv)))
        (Submodule.smul_mem _ _ (Φ.family_mem _ hv)),fun s hs => ?_⟩
    exact Φ.diagonal hc h hv hs.1
  | zero => exact ⟨0,zero_mem _,fun s _ => hasDerivAt_const s 0⟩
  | add F G _ _ hF hG =>
    obtain ⟨F',h₁,hF⟩ := hF
    obtain ⟨G',h₂,hG⟩ := hG
    exact ⟨F' + G',add_mem h₁ h₂,fun s hs => (hF s hs).add (hG s hs)⟩
  | smul c F _ hF =>
    obtain ⟨F',h₁,hF⟩ := hF
    exact ⟨c • F',Submodule.smul_mem _ c h₁,fun s hs => (hF s hs).const_smul c⟩

omit hc in
private theorem family_tame : Tame (Φ.family : Set (ℝ → H)) Φ.order := by
  intro F hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨h,v,_,rfl⟩ := hF
    obtain ⟨C,hC,hb⟩ := Φ.bound h
    refine ⟨C * ‖v‖,by positivity,fun s hs => ?_⟩
    rw [mul_right_comm]
    exact ((Φ.op h s s).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg v))
  | zero => exact ⟨0,le_rfl,fun s _ => by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨C,hC,hF⟩ := hF
    obtain ⟨D,hD,hG⟩ := hG
    refine ⟨C + D,add_nonneg hC hD,fun s hs => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hF s hs) (hG s hs))
  | smul c F _ hF =>
    obtain ⟨C,hC,hF⟩ := hF
    refine ⟨‖c‖ * C,by positivity,fun s hs => ?_⟩
    rw [mul_assoc]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hF s hs) (norm_nonneg c))

variable [CompleteSpace H]

theorem limit (h : J) (hv : v ∈ orbit U) :
    ∃ x, Tendsto (fun s => Φ.op h s s v) (𝓝[>] 0) (𝓝 x) :=
  boundary_limit (Φ.family_closed hc) Φ.order Φ.family_tame (Φ.family_mem h hv)

/-- The field on the smooth vectors. -/
def field (h : J) : orbit U →ₗ[ℂ] H where
  toFun v := (Φ.limit hc h v.property).choose
  map_add' v w := by
    refine tendsto_nhds_unique (Φ.limit hc h (v + w).property).choose_spec ?_
    refine ((Φ.limit hc h v.property).choose_spec.add (Φ.limit hc h w.property).choose_spec).congr ?_
    exact fun s => (map_add (Φ.op h s s) v.val w.val).symm
  map_smul' c v := by
    refine tendsto_nhds_unique (Φ.limit hc h (c • v).property).choose_spec ?_
    refine ((Φ.limit hc h v.property).choose_spec.const_smul c).congr ?_
    exact fun s => (map_smul (Φ.op h s s) c v.val).symm

theorem field_tendsto (h : J) (v : orbit U) :
    Tendsto (fun s => Φ.op h s s v) (𝓝[>] 0) (𝓝 (Φ.field hc h v)) :=
  (Φ.limit hc h v.property).choose_spec

theorem field_eq (h : J) (v : orbit U) {x : H}
    (hx : Tendsto (fun s => Φ.op h s s v) (𝓝[>] 0) (𝓝 x)) : Φ.field hc h v = x :=
  tendsto_nhds_unique (Φ.field_tendsto hc h v) hx

/-- A field with real weights is symmetric on the smooth vectors. -/
theorem field_symmetric (h : J) (hs : ∀ a, 0 < a → ∀ v w, ⟪v,Φ.op h a a w⟫_ℂ = ⟪Φ.op h a a v,w⟫_ℂ)
    (v w : orbit U) : ⟪v.val,Φ.field hc h w⟫_ℂ = ⟪Φ.field hc h v,w.val⟫_ℂ := by
  have h₁ : Tendsto (fun s => ⟪v.val,Φ.op h s s w⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪v.val,Φ.field hc h w⟫_ℂ) :=
    tendsto_const_nhds.inner (Φ.field_tendsto hc h w)
  have h₂ : Tendsto (fun s => ⟪Φ.op h s s v,w.val⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪Φ.field hc h v,w.val⟫_ℂ) :=
    (Φ.field_tendsto hc h v).inner tendsto_const_nhds
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs'
  exact (hs s hs' v w).symm

/-- A bounded operator commutes with the field if the heated commutators vanish at zero. -/
theorem field_commute (h : J) {Y : H →L[ℂ] H} (hY : ∀ v ∈ orbit U, Y v ∈ orbit U)
    (hs : ∀ v ∈ orbit U, Tendsto (fun s => Φ.op h s s (Y v) - Y (Φ.op h s s v)) (𝓝[>] 0) (𝓝 0))
    (v : orbit U) : Φ.field hc h ⟨Y v,hY _ v.property⟩ = Y (Φ.field hc h v) := by
  refine Φ.field_eq hc h _ ?_
  have h₁ := (Y.continuous.tendsto _).comp (Φ.field_tendsto hc h v)
  have h₂ := (hs v v.property).add h₁
  rw [zero_add] at h₂
  exact h₂.congr fun s => sub_add_cancel _ _

end Heated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
