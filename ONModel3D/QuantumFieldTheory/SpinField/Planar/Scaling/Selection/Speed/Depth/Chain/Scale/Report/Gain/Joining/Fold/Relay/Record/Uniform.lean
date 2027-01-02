module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Stop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Apply one allowance and one vanishing scalar price to both layers at every stopping index. -/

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
    (u : Row a hν h hi hp α Q lab E s x k P Z G β σ H A₂ τ (g i))


open Recovery.Letter (Word)

variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A] {d : ℕ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => system h Q g

local notation "T₀" => ticket (a := a) t

theorem Row.uniform (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hm : j+n ≤ l*j) (ha : OnTime a t G Z G j)
    (hz : Z ≤ D₀) (hG : 0 ≤ G) (hβ : 0 < β) (hL : (B:ℝ)^n ≤ R.val*width L)
    (hr : (j:ℝ)^d ≤ r.val) (hb : Clock.start T₀ σ j r ≤ exp (4*σ*j) ∧
      Clock.positive T₀ σ j ≤ exp (4*σ*j))
    (V : Word A (j^2) → Direction) (z : κ) (fineLayer : Bool) :
    ∀ o ≤ k, Lag.Terminal S₀ B r.val ((S₀).outside i z-u.output z fineLayer)
      (signal h Q k σ V) i o ((B:ℝ)^3*a.a.r) (exp (4*σ*j)) (exp (4*σ*j))
      (Clock.price T₀ a.c G Z σ β d j) 0 := by
  have hl := (by norm_num : (1:ℝ) ≤ 32).trans h.plan.large
  have hv : (j:ℝ)^d ≤ (Layout.level F.ratio r i).val :=
    hr.trans (le_mul_of_one_le_left r.property.le (one_le_pow₀ hl))
  have hB : 0 < (B:ℝ) := F.ratio.property.trans_eq h.plan.ratio
  intro o ho
  exact Clock.uniform (d := T₀) (c := a.c) (G := G) (Z := Z) (σ := σ) (r := r)
    hj hβ hB a.decay.le hv hb.1 hb.2
    (u.stop (t := t) (hj := hj) c hσ hm ha hz hG hβ hL V z fineLayer o ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
