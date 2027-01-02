module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Spacious
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Faces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Result

/-! Convert the same ordinary sample into the two signed responses and the covariance of the physical density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

open Letter.Period.Magnetic.Initial
open Acceleration.Start
open Transfer.RealArc (atoms dual)
open Experiment.Price (rotate)

local notation "s₀" => t.result.solution
abbrev tune : Tuning κ := {t.tuning with normal := t.result.normal, vacuum := t.result.vacuum}

set_option maxHeartbeats 2600000
set_option maxRecDepth 6144

theorem motor [Nonempty κ] (hsp : t.spacious) (hp : t.PointRows) (hvac : t.VacuumRow)
    (W : Flow.Family → ℝ)
    (hi : Place.Invariant t.frame W) (ht : Cube.Preserves t.frame W)
    (hD : ∀ k, Crosses (rotate sp e k) ((s₀).twin.form W))
    (hs : Physical.Sums (atoms s₀) rfl W)
    (hM : Seed.Kernel.PairInvariant t.frame ((dual s₀).form W))
    (hd : ∀ z, Turn.Column.uniform t.frame (Physical.column (atoms s₀) W z))
    (hP : ∀ k,
      Crosses (rotate sp e k) ((t.frame.propagator (s₀).ladder rfl (s₀).climb rfl).form W) ∧
      Crosses (rotate sp e k) ((t.frame.propagator (s₀).ladder rfl
        (t.frame.flat t.result.table) rfl).form W)) :
    Turn.Rigid.Near (s₀).motor W ∧ Turn.Rigid.Far (s₀).motor W ∧
    Turn.Integral.Sphere.Respects (tune t) (s₀).density W := by
  have hA : Room.Ample t.frame (tune t) t.frame.bound := hsp.ample
  have hL := t.placement (1/3) le_rfl
  have hf := t.result.valid.fit
  have hq := t.result.valid.paid
  obtain ⟨hY,hX⟩ := Seed.Kernel.faces t
  refine ⟨near s₀ W hY (fun k => (hP k).1) ?_ (normal t hp) hD ?_,
    far s₀ W hX (fun k => (hP k).2) ?_ (vacuum t hvac) hD ?_,
    Turn.Integral.respects s₀ hL hf hA hi ht hs hM hd⟩
  · exact fun k c => Turn.Integral.fixed s₀ hL hf hq hA hi ht hX k c
  · exact Turn.Integral.source s₀ hL hf hq hA hi ht hX hs hM hd
  · exact Turn.Integral.hollowed hL hf hq hi ht hX t.result.table
  · exact Turn.Integral.tail s₀ hL hf hA hi ht hY hs hM hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
