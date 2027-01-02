module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Stop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Evaluate an actual terminal layer in the calibrated band using the contracted arm and its true free-box comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A κ : Type} [Fintype A] [Fintype κ]
    {m N j B n i L n₀ D l k : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {θ A₀ C b₀ ε G Z D₀ M σ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n p R ρ F b ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {g : ℕ → Readout A ℝ m N j ρ}

local notation "x₀" => center 0 L p
local notation "X₀" => Short.inner hν R b.unit b.base b.left
local notation "Z₀" => Short.outer hν R b.unit b.base b.right

open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Compare (charge realCost)

def start (d : Fee κ) (σ : ℝ) (j : ℕ) (r : Spacing) :=
  exp (σ*j)*(r.val^3*d.top (charge d) (6*exp (σ*j)) (exp (-σ*j)))

def positive (d : Fee κ) (σ : ℝ) (j : ℕ) :=
  exp (σ*j)*d.cut (charge d) (exp (-σ*j))

def scalar (d : Fee κ) (σ : ℝ) (j : ℕ) (c G Z η : ℝ) :=
  d.cut (realCost d c G Z η*d.u.M₀) (exp (-σ*j))

variable [Nonempty A] [DecidableEq κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l M σ}
    {η η' : ℝ} {hj : 1 ≤ j}
    {f : Readout A Direction m N j ρ} {g' : Readout A ℝ m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => h.system Q (fun i => Compare.lift (g i)) g

theorem terminal (c : Certificate d₀ hν h P Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hi : i ≤ n) (hσ : 0 < σ) (hm : j+n ≤ l*j) (ha : OnTime a t G Z η j)
    (hd : Restore.Resolved hν h hi P (g i) Z a.η) (hz : Z ≤ D₀)
    (hr : Restore.Terminal.Close h hi P Q g' (g i) G η')
    (hL : (B:ℝ)^n ≤ R.val*width L) (he : 0 ≤ η') (he' : η' ≤ η)
    (hl : Layout.Leg p b.unit (Layout.level F.ratio r i) f g' D₀ (precision a.u) k
      (Arm.test σ k j))
    (hf : Layout.Fixed p b.unit (Layout.level F.ratio r i) f g')
    (V : Word A (j^2) → Direction) (z : κ) :
    ∀ o ≤ k, Lag.Terminal S₀ B r.val ((S₀).outside i z-(h.outside hi f g' z).value)
      (Relay.center Q ((Truncate.cut k (exp (σ*j)) ∘ V) ∘
        crop (z := p) (W := box (j^2)) (Relative.Certificate.accessible h)))
      i o ((d₀).rate B) (start d₀ σ j r*(d₀).rate B^i)
      (positive d₀ σ j) (scalar d₀ σ j a.c G Z η') 0 := by
  obtain ⟨_,_,_,hstart,hpay,hpay'⟩ := ha.2 hj (Arm.test σ k j)
  obtain ⟨hs,h₀⟩ := Compare.invoice (a := g) (d := t.fee (Arm.test σ k j) j hj) c.measured c.budget c.stable hd hz hr hL he
    a.cost a.positive rfl hl hf z
  intro o ho
  rw [start,mul_assoc (exp (σ*j))]
  exact c.stop hi hσ rfl (show j+i ≤ l*j by omega) hstart V hs hpay h₀ (hpay' η' he') o ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
