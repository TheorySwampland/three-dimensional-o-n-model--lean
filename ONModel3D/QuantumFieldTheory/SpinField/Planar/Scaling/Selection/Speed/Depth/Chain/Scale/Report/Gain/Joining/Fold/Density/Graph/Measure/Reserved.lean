module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Fragment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Touch
import Mathlib.Tactic.Linarith

/-! Track the original label scale at a fixed sphere. Once an old word has entered or cleared the sphere, later cuts may add an explicit list of exceptions without requiring the new caps themselves to clear that sphere. -/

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

open Critical (Spacing)
open Magnetic.Word.Geometry (Allowed scene)
open Flow.Mark.Tree (data item item_draw)
open Flow.Slot (shrinkBy)
variable {v v₀ v₁ : Flow.Family} {i h : Item} {q : Leg} {d B : ℝ} {τ : Spacing}
    {a : Cut.Atom (Contact.form t)} {p : ℕ}

open Finset
variable {g g' : Sphere} {k : ℕ} {ι : Fin v.1}

def Reserved (F : Frame κ) (b : Book κ) (v₀ v : Flow.Family) (g : Sphere) (P : ℕ) : Prop :=
  ∃ S : Finset Leg, S.card ≤ P ∧ ∀ q d, Appears b.unit F.ratio.val v q d →
    q ∈ S ∨ (Appears b.unit F.ratio.val v₀ q d ∧
      (radius (q.1-g.1) ≤ g.2.val → g.2.val ≤ d))

theorem AtScale.thick (hi : AtScale τ F.ratio.val i q d)
    (hf : 4 ≤ F.protect) (h : Room.thick F.protect g i)
    (hs : radius (q.1-g.1) ≤ g.2.val) : g.2.val ≤ d := by
  obtain ⟨h₀,_,h₁⟩ := hi.range F.ratio_ge
  have he := Room.triangle i.center q.1 g.1
  unfold Room.thick at h
  rw [radius_flip g.1 i.center,mul_assoc] at h
  have hp : (0:ℝ) < g.2.val := g.2.property
  have hh := mul_le_mul_of_nonneg_right hf g.2.property.le
  rcases le_max_iff.mp h with ht|ht
  · linarith only [ht,he,hs,h₁,hh,hp]
  linarith only [ht,h₀,hh,hp]

theorem AtScale.spared (hi : AtScale τ F.ratio.val i q d)
    (hf : 4 ≤ F.protect) (h : Room.Spared F.protect F.ratio.val g i)
    (hs : radius (q.1-g.1) ≤ g.2.val) : g.2.val ≤ d := by
  obtain ⟨h₀,h₁,h₂⟩ := hi.range F.ratio_ge
  rcases h with h|h
  · have hp := i.last_pos F.ratio_ge
    have hh := Room.triangle i.center q.1 g.1
    linarith only [h,hh,hs,h₁,h₂,mul_le_mul_of_nonneg_right hf hp.le]
  have hh := i.hole_le (show 1 ≤ F.protect by linarith only [hf])
  exact ((le_add_of_nonneg_left (Room.radial_pos _ _)).trans h.le).trans (hh.trans h₀)

theorem Tracked.clear (h : Tracked F b v₀ v P)
    (hf : 4 ≤ F.protect) (hc : Room.ClearAt F v g) : Reserved F b v₀ v g P := by
  obtain ⟨S,hS,hr⟩ := h
  exact ⟨S,hS,fun q d hq => (hr q d hq).imp_right (fun he => ⟨he,hq.large hf hc⟩)⟩

theorem Tracked.entry (h : Tracked F b v₀ v P)
    (hf : 4 ≤ F.protect) (he : Room.Entry F.protect F.ratio.val g τ v) :
    Reserved F b v₀ v g P := by
  obtain ⟨S,hS,hr⟩ := h
  refine ⟨S,hS,fun q d hq => (hr q d hq).imp_right (fun ha => ⟨ha,?_⟩)⟩
  obtain ⟨l,hl⟩ := hq
  exact hl.thick hf (he.thick l)

theorem Tracked.buffered (h : Tracked F b v₀ v P)
    (hf : 4 ≤ F.protect) (he : Room.Buffered F.protect F.ratio.val g v) :
    Reserved F b v₀ v g P := by
  obtain ⟨S,hS,hr⟩ := h
  refine ⟨S,hS,fun q d hq => (hr q d hq).imp_right (fun ha => ⟨ha,?_⟩)⟩
  obtain ⟨l,hl⟩ := hq
  rcases Nat.eq_zero_or_pos (v.2 l).marks with h₀|h₀
  · exact hl.spared hf (he.points l h₀)
  exact hl.thick hf (he.chains l h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
