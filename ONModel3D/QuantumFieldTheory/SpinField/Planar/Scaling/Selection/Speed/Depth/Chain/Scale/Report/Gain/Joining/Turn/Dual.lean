module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Mounted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Stamp

/-! Identify the dual on the ordinary frame with the inverse zeroth rung after transport. The input need only be close on its original sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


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

open Joint.Change (dual pairing)
open Critical.Interaction (OrthogonalLaw Kernel)
open Experiment.Price (rotate)
local notation "Z" => Table.Map t.frame.Tone
local notation "o" => t.result.table
local notation "P₀" => t.frame.slice t.gain.sheet η.width
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def Sampled (η : Wide) (x : Z) : Prop :=
  ∃ (ν : FieldLaw 2) (K : Kernel 2) (δ : ℝ) (U : Module.End ℝ (κ → ℝ)),
    Spherical.Data ν K δ ∧ OrthogonalLaw ν ∧
      (∀ v, Mark.gram t.frame (Grade.law K δ) (U v) = v) ∧
      t.book.Printed (Grade.law K δ) U t.frame (t.gain.actual η x)

theorem real_transport {x : Z} (hs : Sampled t η x) :
    ∃ w : Calibration.High.Interpret.Stamp X.h X.m.a X.o (J.move x),
      Cube.PhysicalLaw X (J.move x) w := by
  obtain ⟨ν,K,δ,U,hν,ho,hg,hp⟩ := hs
  obtain ⟨w,hb,hl,_⟩ := J.stamp_law hν ho t.invariant t.book_ends hg hp
  refine ⟨w,?_,?_,ν,K,δ,hl,hν,ho⟩
  · rw [hb]; exact Cube.coherent t
  rw [hb]
  exact t.invariant

theorem ordinary_dual :
    ∀ᶠ x in 𝓝 P₀, dual t.result.solution η (t.gain.down x) = (X.gram (J.move x))⁻¹ʳ := by
  have ht : Tendsto t.gain.down (𝓝 P₀) (𝓝 (t.frame.slice o η.width)) := by
    rw [← t.gain.down_slice]
    exact t.gain.down.continuous.tendsto _
  have hu : Tendsto J.move (𝓝 P₀) (𝓝 X.base) := by
    rw [Calibration.High.Supply.base,← J.initial]
    exact J.move.continuous.tendsto _
  filter_upwards [ht.eventually (dual_eq t.result.solution),hu.eventually X.entries,
    ht.eventually (ordinary_pairing t.result.valid.paid)] with x hd hx hy
  rw [hd]
  apply congrArg Ring.inverse
  refine matrix_ext fun i j => ?_
  rw [hy,hx]
  change _ = unmarked X.F
    (Flow.value X.F.cost X.F.period_pos (X.F.put X.o η.width (J.move x)) η.width) i j
  rw [J.read,unmarked_transport J.period J.long J.protect J.ends]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
