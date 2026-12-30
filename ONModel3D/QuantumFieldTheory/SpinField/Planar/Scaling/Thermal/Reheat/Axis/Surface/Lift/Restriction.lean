module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Invariant

/-! Restricting to the heat-generated subspace preserves every ordered
moment, including when the chosen rectangles vary along a word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

open Equator.Loop.Time.Light.Recover (pullback pullback_mul pullback_star pullback_subtype)

def time (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H) (w : ℂ) :
    cyclic C Ω B →L[ℂ] cyclic C Ω B :=
  pullback (cyclic C Ω B).subtypeₗᵢ (C w)

def sharp (C : ℂ → H →L[ℂ] H) (Ω : H) (B : Cut → H →L[ℂ] H) (b : Cut) :
    cyclic C Ω B →L[ℂ] cyclic C Ω B :=
  pullback (cyclic C Ω B).subtypeₗᵢ (B b)

variable (h : Wick T C Ω B)

include h

theorem Wick.time_val {w : ℂ} (hw : 0 ≤ w.im) (x : cyclic C Ω B) :
    (time C Ω B w x).val = C w x.val :=
  (pullback_subtype (h.time_mem hw x.property)).symm

theorem Wick.sharp_val (b : Cut) (x : cyclic C Ω B) :
    (sharp C Ω B b x).val = B b x.val :=
  (pullback_subtype (h.cut_mem b x.property)).symm

theorem Wick.act_val {l : Steps} (hl : Positive l) :
    (act (time C Ω B) (sharp C Ω B) l (origin C Ω B)).val = act C B l Ω := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨s,b⟩ := z
    obtain ⟨hs,hl⟩ := positive_cons.mp hl
    simp only [act,mul_apply_eq_comp,h.time_val (by simpa using hs.le : 0 ≤ ((s:ℂ)*Complex.I).im),
      h.sharp_val,ih hl]

theorem Wick.clock_restrict : Probe.Clock (time C Ω B) (origin C Ω B) where
  unit := h.clock.unit
  zero := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    simp only [h.time_val (by simp : 0 ≤ (0:ℂ).im),h.clock.zero,one_apply_eq_self]
  add := by
    intro w v hw hv
    rw [time,h.clock.add hw hv]
    exact pullback_mul _ fun x : cyclic C Ω B => h.time_mem hv x.property
  adjoint := by
    intro w hw
    rw [time,time,h.clock.adjoint hw,pullback_star]
  fixed := by
    intro w hw
    apply Subtype.ext
    rw [h.time_val hw]
    exact h.clock.fixed hw
  bound := by
    intro w hw
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖(time C Ω B w x).val‖ ≤ 1 * ‖x.val‖
    rw [h.time_val hw]
    exact (C w).le_of_opNorm_le (h.clock.bound hw) _
  strong := fun x =>
    (cyclic C Ω B).subtypeₗᵢ.toContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (h.clock.strong x.val)
  orbit := fun x =>
    (cyclic C Ω B).subtypeₗᵢ.toContinuousLinearMap.adjoint.differentiable.comp_differentiableOn
      (h.clock.orbit x.val)

theorem Wick.restrict : Wick T (time C Ω B) (origin C Ω B) (sharp C Ω B) where
  clock := h.clock_restrict
  self := by
    intro b
    rw [IsSelfAdjoint,sharp,← pullback_star,(h.self b).star_eq]
  norm := by
    intro b
    refine ContinuousLinearMap.opNorm_le_bound _ b.pos.le fun x => ?_
    change ‖(sharp C Ω B b x).val‖ ≤ b.c * ‖x.val‖
    rw [h.sharp_val]
    exact (B b).le_of_opNorm_le (h.norm b) _
  expect := by
    intro l hl
    change ⟪Ω,(act (time C Ω B) (sharp C Ω B) l (origin C Ω B)).val⟫_ℂ = _
    rw [h.act_val hl,h.expect l hl]

theorem Wick.total : cyclic (time C Ω B) (origin C Ω B) (sharp C Ω B) = ⊤ := by
  let K := cyclic (time C Ω B) (origin C Ω B) (sharp C Ω B)
  let J := (cyclic C Ω B).subtypeₗᵢ
  have hk : IsClosed (K : Set (cyclic C Ω B)) := Submodule.isClosed_topologicalClosure _
  have hc : IsClosed (K.map J.toLinearMap : Set H) :=
    J.isometry.isClosedEmbedding.isClosedMap _ hk
  have he : cyclic C Ω B ≤ K.map J.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨_,mem_cyclic hl,h.act_val hl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,he'⟩ := he x.property
  have heq : y = x := Subtype.ext he'
  exact heq ▸ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
