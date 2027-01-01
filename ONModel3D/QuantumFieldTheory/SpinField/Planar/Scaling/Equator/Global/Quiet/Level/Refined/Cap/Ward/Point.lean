module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Motion
import Mathlib.Tactic.FinCases

/-! The Euclidean time-time entry on a compact source avoiding the
time-zero plane. Wick rotation supplies the minus sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real
open Planar.Recovery.Plane.Footprint (planeLift)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field
open Scalar (Test)
open scoped Topology RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ c : ℝ} {f : RealTest} {r R : Spacing}

def Clear (r : Spacing) (f : RealTest) := ∀ x ∈ tsupport ⇑f, r.val < |x 0|

theorem Clear.remote (h : Clear r f) (y : ℂ) : tsupport ⇑f ⊆ Plane.remote (planeLift y) r := by
  intro x hx
  have he := (norm_le_pi_norm (x - planeLift y) 0).trans (Collision.norm_le_radius _)
  change ‖x 0 - 0‖ ≤ _ at he
  rw [sub_zero,Real.norm_eq_abs] at he
  exact (h x hx).trans_le he

theorem gap (a : Test Q c) : ∃ r : Spacing, ∀ x ∈ tsupport ⇑a.f, r.val < x 0 := by
  rcases (tsupport ⇑a.f).eq_empty_or_nonempty with he|he
  · exact ⟨⟨1,one_pos⟩,by simp [he]⟩
  obtain ⟨x,hx,hm⟩ := a.support.exists_isMinOn he (continuous_apply 0).continuousOn
  exact ⟨⟨_,half_pos (a.upper x hx)⟩,fun _ hy => (half_lt_self (a.upper x hx)).trans_le (hm hy)⟩

def aperture (f : RealTest) : Spacing :=
  if h : ∃ r, Clear r f then h.choose else Plane.Vertex.unit

theorem Clear.aperture (h : Clear r f) : Clear (Ward.aperture f) f := by
  have he : ∃ r, Clear r f := ⟨r,h⟩
  rw [Ward.aperture,dite_eq_left he]
  exact he.choose_spec

namespace Tensor

variable (T : Tensor Q Δ)

def insertion (r : Spacing) (y : ℂ) : Radial.Ambient Q :=
  -Plane.Vertex.insertion T.system T.joint (T.tensor 0 0).val (planeLift y) r

theorem insertion_norm (r : Spacing) (y : ℂ) :
    ‖T.insertion r y‖ = (r.val^3)⁻¹ * ‖(T.tensor 0 0).val‖ := by
  rw [insertion,norm_neg,Plane.Vertex.insertion_norm]

theorem insertion_continuous (r : Spacing) : Continuous (T.insertion r) := by
  have hc : Continuous planeLift := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  refine continuous_iff_seqContinuous.mpr fun x y hx => ?_
  exact (Selection.Return.Local.Response.insertion_tendsto T.system T.joint (R := r)
    (T.tensor 0 0).val ((hc.tendsto y).comp hx)).neg

def density (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) (y : ℂ) : ℝ :=
  ⟪T.insertion (aperture f) y,packet T.system c f hf⟫

theorem density_eq (c : ℝ) (hf : HasCompactSupport ⇑f) (h : Clear r f) (y : ℂ) :
    T.density c f hf y = ⟪T.insertion r y,packet T.system c f hf⟫ := by
  rw [density,insertion,insertion,inner_neg_left,inner_neg_left]
  exact congrArg Neg.neg (Plane.Vertex.insertion_change T.system T.joint
    (T.tensor 0 0).property.1 (packet_outside _ _ _ _ (h.aperture.remote y))
    (packet_outside _ _ _ _ (h.remote y)))

theorem density_continuous (c : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    Continuous (T.density c f hf) :=
  (T.insertion_continuous _).inner continuous_const

end Tensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
