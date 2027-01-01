module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Shield
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring
import Mathlib.Tactic.Positivity

/-! After a deletion, both records separate into an identical
interior observable and two exterior observables. -/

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
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

variable [Fintype A] [Fintype U]
    {p : Law (Word (Word A m × U) (2*s))}
    {q : Law (Word (Word A m × U) s)}
    {g : Word (Word A m × U) s → ℝ}

theorem split (H : Layers A) (h : τ u (box s) ⊆ box (2*s))
    (hu : u ∈ box l) (hl : 4*l ≤ r) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine (2*s) m))
    (hp : Shields P b p d k r l) (hq : Shields P b q d k r l)
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box r) g)
    (R : Finset (Fin (d+1))) (hR : R.Nonempty) :
    Fibre.Split P b (crop h) p q d k g (sheet u P H r R) (panel P H r R) := by
  obtain ⟨i,hi⟩ := hR
  let a := radius r i.val
  obtain ⟨har,_,ha',ht⟩ := guard hr (Nat.le_of_lt_succ i.isLt) hs
  have ha : 0 < a := by unfold a; omega
  have hk : Within P (combine s m) := hN.lower (combine_mono _ (by omega))
  have hb : r ≤ combine s m := (show r ≤ s by omega).trans (le_combine _ _)
  have hb' := hb.trans (combine_mono m (by omega : s ≤ 2*s))
  have hi₀ : box (7*a-l) ⊆ box (2*s) := box_subset (by omega)
  have hi₁ : box (7*a-l) ⊆ box s := box_subset (by omega)
  have hd : Shield q b (2*a+l) hi₁ (P.E^k) := by
    intro F hF he
    obtain ⟨G,hG⟩ := hq i hi₁ F hF he
    exact ⟨G,fun H hH hH' => (hG H hH hH').trans (pow_le_pow_of_le_one
      P.positive.le P.small (Nat.le_mul_of_pos_left _ (by positivity)))⟩
  have hgr := reads_margin hg (by omega : r ≤ 2*a)
  refine ⟨2*a+l,7*a-l,hi₀,hi₁,inner P H R r a,outside u P H R r a,outer P H R r a,
    hp i hi₀,hd,center_sees b h hu (by omega) hi₀,
    split_crop P H R h hu ha (by omega) (by omega),Update.Ring.split P H R ha ht,
    ?_,?_,?_,crop_radius h hu (inside_read P H R har),reads_margin (inside_read P H R har)
      (Nat.le_add_right _ _),crop_radius h hu hgr,reads_margin hgr (Nat.le_add_right _ _),
    outside_reads P H R b hi hu (by omega) har,exterior_shrink (outside_read P H R b hi har)
      (Nat.sub_le _ _)⟩
  · intro x
    exact (bounded hk hb H R (box_subset (Update.Ring.inside m ha ht)) x).trans
      (P.pow_mono (by decide))
  · intro x
    exact (deleted_bound hN hb' H R sdiff_subset x).trans (P.pow_mono (by decide))
  exact fun x => (bounded hk hb H R sdiff_subset x).trans (P.pow_mono (by decide))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
