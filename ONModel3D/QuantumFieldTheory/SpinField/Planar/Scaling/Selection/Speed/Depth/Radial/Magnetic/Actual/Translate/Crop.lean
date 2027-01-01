module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Control

/-! A translated record has the same fine restriction and reads
the entire inner output of the original record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update (Layers)
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

theorem fine_crop (h : τ u (box s) ⊆ box N) (x : Word (Word A m × U) N) :
    Update.Fibre.fine (crop h x) = crop (block_place h m) (Update.Fibre.fine x) := by
  apply (group A s m).injective
  rw [← crop_group h]
  simp only [Update.Fibre.fine,Equiv.apply_symm_apply]
  rfl

theorem terminal_crop (b : Word A m × U → Z) (h : τ u (box s) ⊆ box N) :
    Sees (terminal b) (terminal b ∘ crop h) :=
  fun _ _ he => congrArg (crop h) he

theorem center_sees (b : Word A m × U → Z) (h : τ u (box s) ⊆ box N)
    (hu : u ∈ box l) (hn : l+n ≤ s) (hN : box n ⊆ box N) :
    Sees (terminal b ∘ crop h) (innerOutput b hN) := by
  intro x y he
  funext i
  let j := atSite (move_inside (neg_inside hu) hn) i
  have hj : atSite h j = ⟨i.val,hN i.property⟩ := by
    apply Subtype.ext
    exact add_neg_cancel_left u i.val
  have ht : b (x (atSite h j)) = b (y (atSite h j)) := congrFun he j
  rw [hj] at ht
  exact ht

theorem reads_margin {X : Type} {g : Word X s → ℝ}
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box a) g)
    (ha : a ≤ n) : ReadsOn (fun i : ↥(box s) => i.val ∈ box n) g :=
  fun _ _ he => hg _ _ fun i hi => he i (box_subset ha hi)

theorem crop_radius {X : Type} (h : τ u (box s) ⊆ box N)
    (hu : u ∈ box l) {g : Word X s → ℝ}
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box a) g) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box (a+l)) (g ∘ crop h) :=
  fun _ _ he => hg _ _ fun i hi => he (atSite h i) (add_inside hu hi (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
