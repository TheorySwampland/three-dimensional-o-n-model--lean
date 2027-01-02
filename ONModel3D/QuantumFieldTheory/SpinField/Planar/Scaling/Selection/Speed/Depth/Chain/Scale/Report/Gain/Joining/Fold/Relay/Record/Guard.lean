module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Keep the two restored exterior measurements on the same side of the last panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {α : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {hp : ‖p‖ ≤ width m} {t : Budget a.u k l M σ} {hj : 1 ≤ j}

variable {hi : i ≤ n}
    (u : Row a hν h hi hp α Q lab E s x k 0 Z G β σ H A₂ τ (g i))


open Recovery.Letter (Word)
open Clock (start)

variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A] {d : ℕ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => system h Q g

attribute [local instance] Panel.finite
local notation "Y₀" => h.plan.panel h.interior α
local notation "a₀" => a.u.H*(6*D₀)^a.u.l

theorem Row.guard (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ) (z : κ) :
    TreeJet.Guard k (Arm.test σ k j) (Y₀ i).regionᶜ
      (u.output z true - u.output z false) (a₀+a₀) := by
  let d := t.fee (Arm.test σ k j) j hj
  have hu (q : Bool) :
      Rated S₀ d (Y₀ i) (u.output z q) k (Compare.signed d (6*D₀)) a₀ := by
    obtain ⟨_,hl,hf⟩ := u.cost q
    exact Compare.Reading.rated (d := d) (u := fun i => Compare.lift (g i)) (a := g)
      hν c.measured c.budget c.stable h hi (Compare.of_fixed (d := d) rfl hl hf) z
  exact ((hu true).sub (hu false)).guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
