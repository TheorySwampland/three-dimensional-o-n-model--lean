module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Spread.Grid

/-! Control the coefficient moments of full translated sums by stationarity of exactly the same background table. -/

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

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {D : ℝ} {k j : ℕ}

theorem family (hk : 0 < k) (g : ↥(box w) → Word A N → Direction)
    (hg : ∀ c, Potential.Posterior.Envelope q j k D (g c)) :
    Potential.Posterior.Envelope q j k ((box w).card * D) (∑ c, g c) := by
  intro i hi
  have he : (fun x => coeff i ((∑ c, g c) x)) =
      ∑ c, (fun x => coeff i (g c x)) := by
    funext x
    rw [Finset.sum_apply,Finset.sum_apply,map_sum]
  rw [he]
  refine (norm_sum q hk _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun c _ => hg c i hi))

theorem measure (hp : ∀ S x, 0 < entries q S x) (hh : Homogeneous q)
    (hk : 0 < k) (h : w+r ≤ N) {g : Word A r → Direction} (hg : Potential.Posterior.Envelope q j k D g) :
    Potential.Posterior.Envelope q j k ((box w).card * D) (packet h g) := by
  have he : packet h g = ∑ c : ↥(box w), g ∘ crop (move_inside c.property h) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine family hk _ fun c i hi => ?_
  have hw := (table_crop hp hh (move_inside c.property h)).moment (k := k) (M := D)
    (fun x => coeff i (g x))
  exact (moment_iff hp hk _).mp (hw.mpr ((moment_iff hp hk _).mpr (hg i hi)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread
end
