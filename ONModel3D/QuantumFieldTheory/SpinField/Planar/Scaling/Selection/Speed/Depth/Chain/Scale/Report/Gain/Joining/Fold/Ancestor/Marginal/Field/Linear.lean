module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Canon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
/-! Identify the zero-order posterior applied to the current block sum. Only the fine input is cropped before taking the actual advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

open Recovery.Layer.Band.Tree (combine)
open Feedback (summed)
open Tier (lo)
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k s : ℕ} {K : Channel (width m) A} {p z : Letters A} {δ D : ℝ}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hz : ∀ S x, 0 < entries z S x)

theorem central (hh : Homogeneous p) (m s : ℕ) (V : Hilbert p) :
    (Hilbert.tests p).expand (box (combine s m)) (Update.central m s (canon hp V)) =
      blockSum hh m (lo hp s V) := by
  let g := partialWord (canon hp V) s
  have he : Update.central m s (canon hp V) =
      ∑ u : ↥(box m), g ∘ crop (move_inside u.property (child_room m s)) := by
    funext w
    rw [Finset.sum_apply]
    rfl
  rw [he,← Meet.Correction.expand_apply,map_sum,blockSum_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Meet.Correction.expand_apply,expand_crop hh]
  unfold g
  rw [partial_expand,canon_sum]

theorem linear [Nonempty A] (hh : Homogeneous p) (ht : K.push p = z)
    (s : ℕ) (V : Hilbert p) :
    lo hz s (advance hh hp ht (lo hp s V)) =
      (Hilbert.tests z).expand (box s) (Update.potential hc hp s 0 (canon hp V)) := by
  rw [advance_apply,← central hp hh m s V,lo,Sample.localize_apply,Sample.projection]
  refine congrArg _ (funext fun y => ?_)
  rw [Update.potential,Nat.cast_zero,zero_add,inv_one,one_smul,Update.vary,Meet.Coefficient.identity]
  exact (Meet.Taylor.actual_report (Hilbert.sample p hp) ht (Meet.Terminal.support hc s) y _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
