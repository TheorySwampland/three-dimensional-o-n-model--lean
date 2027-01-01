module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Shifted

/-! Compressing the two graph coordinates to a signed sector costs
nothing in either band. No invariance assumption on the regular coordinate is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Projection.Carrier (State)
open scoped Classical

variable {E G W U V J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {ε : ℝ}

variable (h : ε^2 = 1) (D : State E (N Graph) →L[ℝ] State E (N Graph))

def embed : State E (sheet ε) →L[ℝ] State E (N Graph) :=
  frame 1 (axis h).push

def restrict : State E (N Graph) →L[ℝ] State E (sheet ε) :=
  frame 1 (axis h).pull

def compress := (restrict h).comp (D.comp (embed h))

theorem embed_norm (x : State E (sheet ε)) : ‖embed h x‖ = ‖x‖ :=
  frame_norm (a := 1) (fun _ => rfl) (signed h).norm x

theorem restrict_cost (x : State E (N Graph)) : ‖restrict h x‖ ≤ ‖x‖ :=
  frame_cost (a := 1) (fun _ => le_rfl) (contract h) x

theorem compress_tracks {P : E →L[ℝ] U} {S : U →L[ℝ] E}
    {L : U →L[ℝ] U} {T : E →L[ℝ] E} {K r : ℝ}
    (w : Carrier.Tracks P S L T D K r) :
    Carrier.Tracks P S L T (compress h D) K r := by
  have he (x : E) : embed h (Carrier.pure x) = Carrier.pure x :=
    frame_pure _ _ _
  refine ⟨w.nonneg,fun x => ?_,fun x hx => ?_,fun y => ?_⟩
  · change (D (embed h (Carrier.pure x))).1.1 = _
    rw [he,w.pure_read]
  · refine (restrict_cost h _).trans ((w.high (embed h x) hx).trans_eq ?_)
    rw [embed_norm]
  refine (restrict_cost h (D (embed h (Carrier.pure (S y))))).trans ?_
  rw [he]
  exact w.low y

theorem compress_blind (hd : Carrier.Blind D) :
    Carrier.Blind (compress h D) := by
  intro y
  change (D ((0,(axis h).push y),(axis h).push 0)).1.1 = 0
  rw [map_zero,hd]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
