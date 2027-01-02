module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use homogeneity of the real word law to transport a moment of the whole input to any shifted cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate

open Filter Finset PowerSeries WordJet TreeJet
open Reference
open Recovery.Letter (Word)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (crop table_crop)
open Real (exp)
open scoped Classical Topology

variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {a : Letters Y} {n k j r : ℕ} {S : Finset Site} {z : Site}
    {Q : Model (↥S → Y)} {F : Word Y n → Direction} {D ε : ℝ}

theorem transported (hp : ∀ V x, 0 < entries a V x) (hh : Homogeneous a)
    (hm : ∀ x, Q.base x = entries a S x) (hz : StatisticalMechanics.move z (box n) ⊆ S)
    (hf : BoundedJet (Meet.Taylor.table a hp (box n)) k r D F) :
    BoundedJet (baseline Q) k r D (F ∘ crop hz) := by
  have he : baseline Q = Meet.Taylor.table a hp S := by
    ext x
    exact hm x
  rw [he]
  exact ((table_crop hp hh hz).moment (k := r) (M := D) (fun x => testNorm k 1 (F x))).mpr hf

theorem from_envelope (hp : ∀ V x, 0 < entries a V x) (hh : Homogeneous a)
    (hm : ∀ x, Q.base x = entries a S x) (hz : StatisticalMechanics.move z (box n) ⊆ S)
    (hr : 0 < r) (hf : Potential.Posterior.Envelope a k r D F) :
    BoundedJet (baseline Q) k r (((k:ℝ)+1)*D) (F ∘ crop hz) :=
  transported hp hh hm hz (Potential.Posterior.Envelope.jet hp hr hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Truncate
end
