module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Slide.Lower
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split
import Mathlib.Tactic.Positivity

/-! At every nonempty deletion set the two finite records have the same inner energy in coordinates centered at the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide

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

variable {A X U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N} {hs : s ≤ N}
    {b : X → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

variable [Fintype A] [Fintype U] {e : Equiv.Perm ↥(box N)}
    {p : Law (Word (Word A m × U) N)} {q : Law (Word (Word A m × U) s)}
    {g : Word (Word A m × U) s → ℝ} {b' : Word A m × U → Z}

theorem Fits.split (he : Fits u s e) (H : Layers A)
    (h : τ u (box s) ⊆ box N) (hs : s ≤ N) (hr : 16 ≤ r) (hc : cover d r ≤ s)
    (hN : Within P (combine N m))
    (hp : Shields P b' p d k r) (hq : Shields P b' q d k r)
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box r) g)
    (R : Finset (Fin (d+1))) (hR : R.Nonempty) :
    Fibre.Split P b' (extract hs) p q d k g
      (Translate.sheet u P H r R ∘ (turn _ e).symm) (masked P H r R (port m N s u)) := by
  obtain ⟨i,hi⟩ := hR
  let a := radius r i.val
  obtain ⟨har,_,hl,ht⟩ := guard hr (Nat.le_of_lt_succ i.isLt) hc
  have ha : 0 < a := by unfold a; omega
  have hk : Within P (combine s m) := hN.lower (combine_mono _ hs)
  have hb : r ≤ combine s m := (show r ≤ s by omega).trans (le_combine _ _)
  have hi₀ := hp i (box_subset (hl.trans hs))
  have hd : Shield q b' (2*a) (box_subset hl) (P.E^k) := by
    intro F hF hG
    obtain ⟨G,hG⟩ := hq i (box_subset hl) F hF hG
    exact ⟨G,fun H hH hH' => (hG H hH hH').trans (pow_le_pow_of_le_one
      P.positive.le P.small (Nat.le_mul_of_pos_left _ (by positivity)))⟩
  have hgr := Translate.reads_margin hg (by omega : r ≤ 2*a)
  have hcr := core_read (m := m) (s := s) (U := U) P H R N u har
  refine ⟨2*a,7*a,_,_,masked P H r R (core m N a u),
    Translate.outside u P H R r a ∘ (turn _ e).symm,
    masked P H r R (port m N s u \ core m N a u),hi₀,hd,inner_sees b' hs hl,
    ?_,port_core P H R u N r ha ht,?_,?_,?_,extract_read hs hcr,hcr,extract_read hs hgr,
    hgr,he.outside P H R b' hi har hl,port_read P H R N u b' hi har⟩
  · rw [sheet_core P H R h (by omega : a+r ≤ s)]
    funext x
    simp only [Function.comp_apply,Pi.add_apply,he.crop_eq h hs]
  · intro x
    exact (bounded hk hb H R ((core_subset m N u ha ht).trans (filter_subset _ _)) x).trans
      (P.pow_mono (by decide))
  · intro x
    exact (Translate.deleted_bound (u := u) (V := full m N \ τ (width m • u) (box (combine a m))) hN (hb.trans (combine_mono m hs)) H R sdiff_subset
      ((turn _ e).symm x)).trans (P.pow_mono (by decide))
  exact fun x => (bounded (V := port m N s u \ core m N a u) hk hb H R (sdiff_subset.trans (filter_subset _ _)) x).trans
    (P.pow_mono (by decide))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Slide
end
