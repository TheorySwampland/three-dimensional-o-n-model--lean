module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Record

/-! The extra centers from the extensive insertion have no access to the inner half of the parent box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread

open Finset Reference
open WordJet (Direction)
open PowerSeries (coeff coeff_mk)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop block_place table_crop add_inside neg_inside)
open Actual.Update.Ring (combine_add moment_iff)
open Potential.Posterior (Envelope norm_sum)
open Potential.Cell (value block)
open Actual.Jet (Fields Laws point)
open scoped Classical

variable {A X : Type} {w r n m M N : ℕ}

theorem remote (hw : combine M m ≤ w) (hr : 2*r ≤ M) (h : w+r ≤ combine N m)
    (g : Word A r → Direction) (j : ℕ) :
    Far.Away m N M (fun v => coeff j
      ((packet h g - packet ((Nat.add_le_add_right hw r).trans h) g) v)) := by
  intro x y he
  let f (z : Word A (combine N m)) (u : Site) : Direction :=
    if hu : u ∈ box w then g (crop (move_inside hu h) z) else 0
  have eq (z : Word A (combine N m)) (a : ℕ) (ha : a ≤ w) :
      packet ((Nat.add_le_add_right ha r).trans h) g z = ∑ u ∈ box a, f z u := by
    rw [packet,← sum_attach (box a)]
    refine sum_congr rfl fun u _ => ?_
    simp only [f,dite_eq_left (Critical.Cut.box_subset ha u.property)]
  have eq' (z : Word A (combine N m)) :
      (packet h g - packet ((Nat.add_le_add_right hw r).trans h) g) z =
        ∑ u ∈ box w \ box (combine M m), f z u := by
    rw [Pi.sub_apply,eq z w le_rfl,eq z _ hw,sum_sdiff_eq_sub (Critical.Cut.box_subset hw)]
  dsimp only
  rw [eq',eq']
  refine congrArg (coeff j) (sum_congr rfl fun u hu => ?_)
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hu
  simp only [f,dite_eq_left hu]
  refine congrArg g (funext fun a => he _ ?_)
  change u + a.val ∉ box (combine (M/2) m)
  intro hx
  apply hv
  simpa only [add_neg_cancel_right] using add_inside hx (neg_inside a.property)
    (combine_add m (show M/2+r ≤ M by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread
end
