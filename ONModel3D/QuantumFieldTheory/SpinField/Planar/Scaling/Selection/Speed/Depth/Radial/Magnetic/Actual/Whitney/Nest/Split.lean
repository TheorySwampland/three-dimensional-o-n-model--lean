module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split
import Mathlib.Tactic.Positivity

/-! After deleting a shell both perturbations have the same inner part. Only the extensive pressure has a new outer term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

variable [Fintype A] [Fintype U]
    {b : Word A m × U → Z} {p : Law (Word (Word A m × U) N)}
    {q : Law (Word (Word A m × U) s)} {g : Word (Word A m × U) s → ℝ}

theorem separate (H V : Layers A) (h : s ≤ N) (hr : 16 ≤ r) (hs : cover d r ≤ s)
    (hN : Within P (combine N m))
    (hp : Shields P b p d k r) (hq : Shields P b q d k r)
    (hg : ReadsOn (fun i : ↥(box s) => i.val ∈ box r) g)
    (R : Finset (Fin (d+1))) (hR : R.Nonempty) :
    Update.Fibre.Split P b (extract h) p q d k g (mask P H V r h R) (mask P H V r (le_refl s) R) := by
  obtain ⟨i,hi⟩ := hR
  let a := radius r i.val
  obtain ⟨har,_,hl,ht⟩ := guard hr (Nat.le_of_lt_succ i.isLt) hs
  have ha : 0 < a := by unfold a; omega
  have hk : Within P (combine s m) := hN.lower (combine_mono _ h)
  have hb : r ≤ combine s m := (show r ≤ s by omega).trans (le_combine _ _)
  have he := hp i (box_subset (hl.trans h))
  have hd : Shield q b (2*a) (box_subset hl) (P.E^k) := by
    intro F hF he
    obtain ⟨G,hG⟩ := hq i (box_subset hl) F hF he
    exact ⟨G,fun H hH hH' => (hG H hH hH').trans (pow_le_pow_of_le_one
      P.positive.le P.small (Nat.le_mul_of_pos_left _ (by positivity)))⟩
  have hgr : ReadsOn (fun j : ↥(box s) => j.val ∈ box (2*a)) g :=
    fun x y e => hg x y fun j hj => e j (box_subset (by unfold a; omega) hj)
  have hi' : ReadsOn (fun j : ↥(box s) => j.val ∈ box (2*a))
      (inner P H R r a + inner P V R r a : Word (Word A m × U) s → ℝ) :=
    fun x y e => congrArg₂ (· + ·) (inside_read P H R har x y e) (inside_read P V R har x y e)
  have hg' : a+r ≤ s := by unfold a; omega
  refine ⟨2*a,7*a,_,_,inner P H R r a + inner P V R r a,
    outer P H R r a + outer P V R r a ∘ extract h,outer P H R r a + outer P V R r a,
    he,hd,inner_sees b h hl,transport P H V r h R ha hg' ht,
    transport P H V r (le_refl s) R ha hg' ht,?_,?_,?_,extract_read h hi',hi',
    extract_read h hgr,hgr,?_,?_⟩
  · intro x
    exact (P.abs_add (bounded hk hb H R (box_subset (Update.Ring.inside m ha ht)) x)
      (bounded hk hb V R (box_subset (Update.Ring.inside m ha ht)) x)).trans (P.pow_mono (by decide))
  · intro x
    exact (P.abs_add (bounded hN (hb.trans (combine_mono _ h)) H R sdiff_subset x)
      (bounded hk hb V R sdiff_subset (extract h x))).trans (P.pow_mono (by decide))
  · intro x
    exact (P.abs_add (bounded hk hb H R sdiff_subset x)
      (bounded hk hb V R sdiff_subset x)).trans (P.pow_mono (by decide))
  · intro x y ht' ho
    exact congrArg₂ (· + ·) (outside_read P H R b hi har x y ht' ho)
      (outside_read P V R b hi har (extract h x) (extract h y) (terminal_sees b h ht')
        fun i e => ho ⟨i.val,box_subset h i.property⟩ e)
  · intro x y ht' ho
    exact congrArg₂ (· + ·) (outside_read P H R b hi har x y ht' ho)
      (outside_read P V R b hi har x y ht' ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
