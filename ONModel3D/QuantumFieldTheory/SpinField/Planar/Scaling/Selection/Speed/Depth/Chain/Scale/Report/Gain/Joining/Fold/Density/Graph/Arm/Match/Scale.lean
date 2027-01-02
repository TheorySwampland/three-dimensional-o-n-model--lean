module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Support

/-! Shrink the old domain and both functionals by precisely the
same scale. The capacity for new legs is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open Critical (Spacing)
open Graph.Measure (Agrees Supported scaled Contains)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {ε : ℝ} {j P : ℕ}
    {O : Multiset Leg → Prop} {L L' : Space Direction →ₗ[Direction] Direction}
    {a : Spacing}

def domain (O : Multiset Leg → Prop) (a : Spacing) (w : Multiset Leg) :=
  O (w.map (resizeLeg a)) ∨ w.map (resizeLeg a) = 0

theorem move (a : Spacing) (w : Multiset Leg) :
    Flow.Mark.move Direction a (w.map (token Direction)).prod =
      ((w.map (resizeLeg a)).map (token Direction)).prod := by
  rw [map_multiset_prod,Multiset.map_map,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ => move_token _ _ _)

theorem scale (a : Spacing) (h : Agrees L L' O P) :
    Agrees (scaled L a) (scaled L' a) (domain O a) P := by
  intro w hw v hv
  rw [Measure.scaled_apply,Measure.scaled_apply,move,Multiset.map_add]
  refine h _ ?_ _ (by rwa [Multiset.card_map])
  rcases hw with hw|rfl
  · exact hw
  exact Or.inr (Multiset.map_zero _)

theorem support (hc : Contains O b t a ε j) {u : Contact.Words t} (hu : Ready ε t j u) :
    Supported (domain O a) (original b t u) := by
  rw [original,← Multiset.map_map]
  refine Measure.supported (Or.inl ?_)
  unfold domain
  rw [Multiset.map_map]
  exact hc u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
