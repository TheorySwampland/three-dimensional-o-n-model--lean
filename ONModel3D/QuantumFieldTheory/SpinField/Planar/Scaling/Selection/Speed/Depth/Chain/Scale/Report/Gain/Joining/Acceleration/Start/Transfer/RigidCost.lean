module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RigidHeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.FreeCost

/-! Changing the embedding fixes the entire ambient frame and its tuning. Retain both along the chosen sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Price (freeBook)
open Critical NonGaussian MeasureTheory Filter Network Network.Flow
open Equator.Rigid (Measured)
open Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)

variable {Q : FieldLaw 2} {Δ p A u a b : ℝ} {η : Wide} {β r : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}
    (s : Spectrum Q Δ) (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem rigid_height_cost [FiniteDimensional ℝ (low Q Δ p)]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) (hQ : Q ∈ clusterLaws ν S f)
    (hp : 3 ≤ p) (hA : 4096 ≤ A) (hβ : 1 < β)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ Mobius.Table.unit/2)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hη : η.val ≤ 1/10) :
    ∃ d > p, ∃ P : ℝ, d < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector s.system s.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), freeBook s e c ∧ ∀ᶠ j : ℕ in atTop,
      ∃ (w : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template s e q y a b A β j c w (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (X : Supply (Fin n) Q Δ p d u η),
        t.spacious ∧ (∃ k, X.F.ends.unit.val = (Slot.scale X.F k).val) ∧
          Experiment.Price.Embedded s X ∧ Nonempty (Transport t.result.valid t.result.bound t.gain X) ∧
          X.F.cost = t.gain.a * t.frame.cost ∧ X.N = {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum} := by
  obtain ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,hc⟩ :=
    free_aligned_height_cost s y hν hS hf hw hQ hp hA hβ ha hab hb hu hu' hη
  refine ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc] with j hj
  obtain ⟨w,t,X,hsp,hunit,⟨J⟩,hcost,hN⟩ := hj
  obtain ⟨U,hU,hfixed⟩ := Experiment.Price.embedding s e X t (J.ends.trans t.book_ends)
  let m' := { X.m with embed := U, project := hU }
  let Y : Supply (Fin n) Q Δ p d u η := { X with m := m' }
  exact ⟨w,t,Y,hsp,hunit,hfixed,
    ⟨⟨J.move,J.initial,J.read,J.period,J.long,J.protect,J.ends,J.price⟩⟩,hcost,hN⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
