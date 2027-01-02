module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Ladder.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Sheet

/-! Use the actual measured inverse at each lower endpoint. Only its constant coefficient requires a uniform bound at the physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Filter Critical Finset NonGaussian Reference WordJet TreeJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open Relay (Fee)
open scoped Classical Topology Matrix

attribute [local instance] Relay.Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1750000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Relay.Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "S₀" => h.system Q f g

variable (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)

include c in
theorem valid (he : F.ends = t.book.ends) (hi : i < n) :
    Valid (weighted F.ends (Ladder.raw h Q f g i 0)) (Matrix.of ((S₀).inverse i)) := by
  apply valid_of_inverse
  · change Ladder.matrix h Q f g i 0 * Matrix.of ((S₀).inverse i) = 1
    rw [Ladder.gram h Q f g he hi,h.system_inverse Q f g hi]
    simp only [h.system_inside Q f g hi,h.system_outside Q f g hi]
    exact (h.measured t hi f g P c.budget c.precision c.first c.second c.stable (c.leg i hi)
      hν c.measured (c.accuracy i hi) (c.height i hi) c.nonneg c.slack.gram).1
  intro a b
  exact (test_constant t.k t.r _).trans ((c.indexed hi).fixed a b).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
