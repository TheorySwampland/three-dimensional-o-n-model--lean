module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Route

/-! Pass the mixed words from the normalized chart through its physical offset. This identifies exactly the labels used by the common lattice reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

variable {v : Flow.Family} {i a : ℤ}
    {O' : Multiset Leg → Prop}

theorem route_word (b : Book κ) (t : F.Tone) (v : Flow.Family) (z : Point 2) (a : ℤ)
    (u : Words t) :
    (u.map (resizeLeg (unit F v) ∘ lettersAt b t)).map (placeLeg (z,F.tone a)) =
      (Align.relabel b t (Flow.period F.ratio.val F.period v + a) u).map (Limb.shift z) := by
  rw [Multiset.map_map,Align.relabel,Multiset.map_map]
  exact Multiset.map_congr rfl fun q _ => shift_unit F z v a (lettersAt b t q)

theorem Route.passage (h : Route F z a L L' O O' P)
    (he : i = Flow.period F.ratio.val F.period v + a)
    (hu : Mixed O' P (u.map (resizeLeg (unit F v) ∘ lettersAt b t))) :
    let w := (Align.relabel b t i u).map (Limb.shift z)
    Mixed O P w ∧ Reconcile.Dynamic.physical b (scaled L' (unit F v)) t u =
      L (w.map (token Direction)).prod := by
  have hv := h _ hu
  dsimp only at hv ⊢
  rw [route_word] at hv
  rw [he,rescale]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
