module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Translate

/-! The central input is the block sum of the potential cropped at
the coarse radius. Its difference from the full block sum decays
rapidly in all moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Meet.Restart.Layer (block block_apply shiftMap)
open Insertion (crop Close)
open Balance (partialWord move_inside child_room expand_crop partial_expand)

theorem central (hk : K.push q = q) (hh : Homogeneous q)
    (hq : ∀ S x, 0 < entries q S x) (x : regular hk) (s : ℕ) :
    inject hk (combine s m) (Update.central m s (canon hq x.val)) =
      Meet.Restart.Layer.block hk hh (crop hk s x) := by
  let g := partialWord (canon hq x.val) s
  have he : Update.central m s (canon hq x.val) =
      ∑ u : ↥(box m), g ∘ Balance.crop (move_inside u.property (child_room m s)) := by
    funext w
    rw [Finset.sum_apply]
    rfl
  apply Subtype.ext
  rw [he,map_sum,Submodule.coe_sum,Meet.Restart.Layer.block_apply,← sum_coe_sort (box m)]
  refine sum_congr rfl fun u _ => ?_
  change (Hilbert.tests q).expand (box (combine s m)) (g ∘ Balance.crop (move_inside u.property (child_room m s))) = _
  rw [expand_crop hh]
  unfold g
  rw [partial_expand,canon_sum]
  rfl

theorem block_close (hk : K.push q = q) (hh : Homogeneous q) (x : regular hk) :
    Close (fun n => Meet.Restart.Layer.block hk hh (crop hk n x)) (fun _ => Meet.Restart.Layer.block hk hh x) := by
  simp only [Meet.Restart.Layer.block,LinearMap.sum_apply]
  exact Close.sum (box m) (fun i n => shiftMap hk hh i (crop hk n x))
    (fun i _ => shiftMap hk hh i x) fun i _ =>
      Insertion.Variation.moved_close hk hh (fun _ => i) x
        (D := 1) (s := id) (.of_forall fun n => by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
