module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Stop

/-! Stop the measured relay at its own exterior word. The last menu need not agree with the constant table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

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

open Recovery.Letter (Word)
open Relay.Record (signal)
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => h.system Q f g

theorem terminal (c : Certificate d₀ hν h α Q f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hl : Layout.Leg p b.unit (Layout.level F.ratio r n) (f n) (g n)
      D₀ (precision a.u) k (Arm.test σ k j))
    (hf : Layout.Fixed p b.unit (Layout.level F.ratio r n) (f n) (g n))
    (V : Word A (j^2) → Direction) (z : κ) :
    Lag.Terminal S₀ B r.val ((S₀).outside n z) (signal h Q k σ V) n k ((d₀).rate B)
      (Clock.start d₀ σ j r*(d₀).rate B^n) (Clock.positive d₀ σ j)
      ((d₀).cut (Compare.charge d₀) (exp (-σ*j))) 0 := by
  obtain ⟨_,_,_,hstart,hpay,_⟩ := ha.2 hj (Arm.test σ k j)
  have ho := Compare.Reading.rated (d := d₀) (u := f) (a := g)
    hν c.measured c.budget c.stable h (le_refl n)
    (Compare.of_fixed (d := d₀) (σ := σ) rfl hl hf) z
  rw [h.system_terminal Q f g le_rfl,Clock.start,mul_assoc (exp (σ*j))]
  exact c.stop le_rfl hσ rfl hm hstart V (priced ho le_rfl) hpay
    (priced ho (Nat.zero_le _)) hpay k le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
