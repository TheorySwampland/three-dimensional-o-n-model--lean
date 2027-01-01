module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Choose

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.FreeSelect

/-! Retain the selected support as the high band and the annular chart are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Price (freeBook)
open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

open Letter.Packet.Field.Annulus.Symmetry (sector_finite)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}
    {D : ℝ}

theorem free_aligned_height (s : Spectrum Q Δ)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f) (hA : 4096 ≤ A)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2)
    (hβ : 1 < β) (hD : 3 ≤ D) :
    ∃ P : ℝ, D < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (u : OrthonormalBasis (Fin l) ℝ (sector s.system s.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), freeBook s e c ∧ ∀ᶠ j : ℕ in atTop,
      ∃ d : Fin n → Outside →₀ ℝ, ∃ t : Template s e u y a b A β j c d
        (((β:ℝ)^j)^D / ((β:ℝ)^j)^3), t.spacious ∧
          ∃ k, t.frame.ends.unit.val = (Slot.scale t.frame k).val := by
  obtain ⟨m,hm⟩ := exists_nat_gt D
  let k := m + 20
  let p := (((k+2)*2:ℕ):ℝ)
  have hk : D < (k:ℝ) := hm.trans_le (by exact_mod_cast (Nat.le_add_right m 20))
  have hp : D < p := hk.trans_le (by unfold p; exact_mod_cast (show k ≤ (k+2)*2 by omega))
  let _ := s.system.finite p
  let _ := sector_finite s.system s.orthogonal p
  let e := stdOrthonormalBasis ℝ (low Q Δ p)
  let u := stdOrthonormalBasis ℝ (sector s.system s.orthogonal p)
  refine ⟨p,hp,inferInstance,_,_,e,u,?_⟩
  exact free_aligned_selection s e u y hν hS hf hw hQ hA ha hab hb hβ (by unfold k; omega) hD hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
