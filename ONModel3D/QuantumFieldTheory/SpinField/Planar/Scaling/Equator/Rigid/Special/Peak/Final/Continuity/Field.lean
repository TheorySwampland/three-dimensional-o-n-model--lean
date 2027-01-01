module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Bounded
import Mathlib.Tactic.Positivity

/-! Parameter continuity for sources supported in a single
compact set and for magnetic insertions integrated against them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Critical Set MeasureTheory Real Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth)
open Equator.Quiet.Profile (amp)
open Source.Insertion (point_measurable field_measurable point_le)
open QFTInfra.Foundation (Point)

variable {A : Type*} [TopologicalSpace A]

structure Supported (f : A → Point 2 → ℝ) : Prop where
  joint : Continuous (Function.uncurry f)
  compact : ∃ K : Set (Point 2), IsCompact K ∧ ∀ a x, x ∉ K → f a x = 0

namespace Supported

variable {F : Frame} {f g : A → Point 2 → ℝ}

theorem slice (h : Supported f) (a : A) : Continuous (f a) :=
  h.joint.comp (continuous_const.prodMk continuous_id)

theorem eval (h : Supported f) (x : Point 2) : Continuous (fun a => f a x) :=
  h.joint.comp (continuous_id.prodMk continuous_const)

theorem mul (h : Supported f) (hg : Continuous (Function.uncurry g)) :
    Supported (fun a => f a * g a) := by
  obtain ⟨K,hK,hk⟩ := h.compact
  exact ⟨h.joint.mul hg,K,hK,fun a x hx => by rw [Pi.mul_apply,hk a x hx,zero_mul]⟩

theorem removed (h : Supported f) (F : Frame) (u : ℝ) (z : Site) :
    Supported (fun a => F.removed u z (f a)) :=
  h.mul (g := fun _ x => cut u (x-F.position z))
    ((cut_smooth u).continuous.comp (continuous_snd.sub continuous_const))

theorem envelope [CompactSpace A] (h : Supported f) :
    ∃ B : Point 2 → ℝ, Integrable B ∧ ∀ a x, |f a x| ≤ B x := by
  obtain ⟨K,hK,hk⟩ := h.compact
  obtain ⟨C,hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn h.joint.continuousOn
  refine ⟨K.indicator (fun _ => C),
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet,?_⟩
  intro a x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,← Real.norm_eq_abs]
    exact hC (a,x) ⟨mem_univ _,hx⟩
  rw [indicator_of_notMem hx,hk a x hx,abs_zero]

theorem field [CompactSpace A] [FirstCountableTopology A] (h : Supported f) (hρ : 0 < F.ρ) :
    Bounded (fun a => F.field (f a)) := by
  obtain ⟨B,hB,hb⟩ := h.envelope
  let H := fun x => B x * (amp F.ν F.t)⁻¹
  have hH : Integrable H := hB.mul_const _
  have hu (a : A) (σ : SpinConfiguration 2) (x : Point 2) :
      ‖f a x * F.point x σ‖ ≤ H x := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hb _ _) (point_le hρ _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hb a x))
  refine ⟨fun a => field_measurable _ (h.slice a).measurable,?_,
    |∫ x, H x|,abs_nonneg _,fun a σ => ?_⟩
  · intro σ
    have hm := Measurable.of_uncurry_right (f := F.point) (y := σ) (point_measurable F)
    exact continuous_of_dominated (bound := H)
      (fun a => ((h.slice a).measurable.mul hm).aestronglyMeasurable)
      (fun a => .of_forall (hu a σ)) hH
      (.of_forall fun x => (h.eval x).mul continuous_const)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hH (.of_forall (hu a σ))).trans (le_abs_self _)

end Supported

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end
