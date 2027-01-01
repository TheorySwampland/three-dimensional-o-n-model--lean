module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Region

/-! Translate price covariance on the spherical grid to the actual permutation of visible and remote slot labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution number origin embed turn)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Translation.Placement (Beyond)
open scoped Classical Topology

namespace Domain

variable {n N : ℕ} {R : Resolution} {d : Spacing}
    {i j : Fin (R.count n)}

open Equator.Rigid (normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior.Ball (values)
open Translation.Placement (Outer Cell Decoder Index tests margin bundle At)
open Selection.Letter.Packet.Field.Radial (System)
open Reading (groupedReader)
variable {A : Type} [Fintype A] {m : ℕ} {Δ : ℝ} {Q : FieldLaw 2}
    {W : Reader A} {a : Decoder Index A}

open Recovery.Letter.Restart.Symmetry (digit)
open Carrier.Spin (carryWord)

variable [MeasurableSpace A] {T : Translation.Tilt (Word A m)}
    {τ : ℝ} {β : Group3 →* Equiv.Perm A} {g : Group3}

omit [Fintype A] in
theorem prices (ht : T.zone = zone R n N d)
    (hi : ∀ z : ↥(box N), ∀ x,
      (1 + T.u (digit g.1 N z).val (carryWord β g m x) τ).re = (1 + T.u z.val x τ).re)
    (ho : ∀ k : Fin (R.count n), Beyond R n N k d origin → ∀ x,
      (1 + T.u (label N (moved (R := R) (n := n) g k)) (carryWord β g m x) τ).re =
        (1 + T.u (label N k) x τ).re) :
    Exchange.PricedCells T τ β N n R (index R n N) g := by
  refine ⟨hi,fun z => ?_⟩
  obtain ⟨hz,hu⟩ := Finset.mem_sdiff.mp z.property
  have hz' : z.val ∈ zone R n N d := (show T.zone ⊆ zone R n N d from ht.le) hz
  obtain ⟨he,hb⟩ := decode hz' hu
  let j := moved g (index R n N z.val)
  have hj : label N j ∈ T.zone := by
    rw [ht]
    exact included (beyond g hb)
  refine ⟨⟨label N j,Finset.mem_sdiff.mpr ⟨hj,outside N j⟩⟩,?_,?_⟩
  · exact (congrArg (number (R.width n)) (recover (R := R) (n := n) N j)).trans
      (address g (index R n N z.val))
  intro x
  exact (ho _ hb x).trans (by rw [he])

end Domain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
