module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Read


/-! A bounded approximation to the test on a partial block uses just the central letters inside the first ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U I : Type} {m N n s r d k : ℕ} {u v : Site}
    {P : Precision} {H : Layers A} {δ D : ℝ}

def stem (V : Finset ↥(box m)) (H : Layers A) (s : ℕ) (x : Word A (combine s m)) :=
  ∑ i ∈ V, partialWord H s (crop (move_inside i.property (child_room m s)) x)

theorem stem_full (H : Layers A) (m s : ℕ) :
    stem (univ : Finset ↥(box m)) H s = central m s H := rfl

def bud (V : Finset ↥(box m)) (P : Precision) (H : Layers A) (hr : r ≤ s)
    (x : Word (Word A m × U) s) :=
  stem V (trimLayer P H) r (extract (combine_mono m hr) (Fibre.fine x))

theorem bud_read (V : Finset ↥(box m)) (P : Precision) (H : Layers A) (hr : r ≤ s) :
    ReadsOn (fun i : ↥(box s) => i.val ∈ box r)
      (bud V P H hr : Word (Word A m × U) s → ℝ) := by
  intro x y he
  refine congrArg (stem V (trimLayer P H) r) (funext fun i => fine_read he _ ?_)
  exact i.property

theorem card_ok {V : Finset ↥(box m)} (hs : Within P (combine s m)) :
    (V.card:ℝ) ≤ P.H := by
  have h := card_le_univ V
  rw [Fintype.card_coe] at h
  exact (Nat.cast_le.mpr h).trans (hs.lower (Nat.le_add_left _ _)).volume

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x) (J : Word A m → Law U)

theorem stem_cut (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ s) (hs : Within P (combine s m)) (V : Finset ↥(box m)) :
    Fibre.Cut P (record hq J s) k (stem V H s ∘ Fibre.fine) (bud V P H hr) := by
  refine group_cut hq J hh hk hd hD hf he hr (le_combine s m) hs (card_ok (V := V) hs)
    Subtype.val (G := stem V (trimLayer P H) r ∘ extract (combine_mono m hr))
    (fun v _ => move_inside v.property (child_room m s)) ?_ ?_
  · intro x
    unfold stem
    rw [← sum_attach]
  intro x
  rw [Function.comp_apply,stem,← sum_attach]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
