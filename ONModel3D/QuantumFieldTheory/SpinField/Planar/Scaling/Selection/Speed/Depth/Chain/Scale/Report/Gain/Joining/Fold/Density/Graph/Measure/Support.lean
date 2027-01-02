module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.State

/-! Transport the old open state and all its measured products back from the shrink. The old program may contain arbitrarily many internal walls. -/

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

open Reconcile.Dynamic (physical dual state)
open Critical (Spacing)
open Finset

def Contains (O : Multiset Leg → Prop) (b : Book κ) (t : F.Tone) (a : Spacing)
    (ε : ℝ) (j : ℕ) : Prop :=
  ∀ u : Words t, Ready ε t j u →
    O (u.map (resizeLeg a ∘ lettersAt b t)) ∨ u.map (resizeLeg a ∘ lettersAt b t) = 0

theorem original_scale (a : Spacing) (b : Book κ) (t : F.Tone) (u : Words t) :
    Flow.Mark.move Direction a (Limb.original b t u) =
      ((u.map (resizeLeg a ∘ lettersAt b t)).map (token Direction)).prod := by
  rw [Limb.original,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ => move_token _ _ _)

variable [Fintype κ] [DecidableEq κ]
    {a : Spacing} {v : Flow.Family}

theorem Contains.program (h : Contains O b t a ε j)
    (hc : Contact.Valid b t ε j) (ha : Agrees L L' O P) :
    state b (scaled L' a) (dual b (scaled L' a)) F t.val.val =
      state b (scaled L a) (dual b (scaled L a)) F t.val.val := by
  refine Measure.program hc fun u hu => ?_
  rw [rescale,rescale]
  exact ha.read (supported (h u hu))

theorem Contains.support (h : Contains O b t a ε j)
    (hc : Contact.Valid b t ε j) (L : Space Direction →ₗ[Direction] Direction) :
    Supported O (Flow.Mark.move Direction a (state b L (dual b L) F t.val.val)) := by
  rw [expansion,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,original_scale]
  refine Submodule.smul_mem _ _ (supported (h _ ?_))
  exact hc i _ (Multiset.mem_cons.mpr (Or.inl rfl))

theorem Contains.actual (h : Contains O b t (unit F v) ε j)
    (hf : Fit F) (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v)
    (hc : Contact.Valid b t ε j) (ha : Agrees L L' O P) :
    state b L' (dual b L') F v = state b L (dual b L) F v ∧
    Supported O (state b L (dual b L) F v) := by
  have he := congrArg (Flow.Mark.move Direction (unit F v)) (h.program hc ha)
  have hs := h.support hc (scaled L (unit F v))
  rw [transported b L' _ hf t.val.property.1,transported b L _ hf t.val.property.1,ht,restore] at he
  rw [transported b L _ hf t.val.property.1,ht,restore] at hs
  exact ⟨he,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
