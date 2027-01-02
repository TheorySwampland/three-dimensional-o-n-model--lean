module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Retain the initial exponential decay in the full difference of the two last measurements. -/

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

variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A] {d : ℕ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => system h Q g

attribute [local instance] Panel.finite
local notation "Y₀" => h.plan.panel h.interior α
local notation "T₀" => ticket (a := a) t


variable {ψ δ₀ : ℝ}
local notation "v₀" => Subtype.val (Layout.level F.ratio r i)
local notation "U₀" => exp (4*σ*j)
local notation "rate₀" => (B:ℝ)^3*a.a.r

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [DecidableEq κ] in
theorem real_small (hs : Schedule a t m d j G Z β H A₂ ψ δ₀)
    (hσ : 0 < σ) (hβ : 0 < β) (hv : (j:ℝ)^d ≤ v₀) :
    Clock.scalar T₀ σ j a.c G Z (tolerance F r i G β) ≤ U₀ := by
  have hj' : 1 ≤ (j:ℝ) := Nat.one_le_cast.mpr hs.timely.1
  have hp := pow_pos (zero_lt_one.trans_le hj') d
  have hc : Clock.scalar T₀ σ j a.c G Z (tolerance F r i G β) ≤
      Clock.price T₀ a.c G Z σ β d j :=
    Clock.scalar_bound T₀ a.c G Z σ j (Real.rpow_nonneg (hp.le.trans hv) _)
      (Real.rpow_le_rpow_of_nonpos hp hv (neg_nonpos.mpr hβ.le))
  exact hc.trans (hs.small.trans (Real.one_le_exp_iff.mpr (by positivity)))

theorem Row.geometric (c : Certificate d₀ hν h α Q (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hm : j+n ≤ l*j) (ha : Schedule a t m d j G Z β H A₂ ψ δ₀)
    (hz : Z ≤ D₀) (hG : 0 ≤ G) (hβ : 0 < β) (hL : (B:ℝ)^n ≤ R.val*width L)
    (hv : (j:ℝ)^d ≤ v₀) (hr : r.val ≤ B*(j:ℝ)^d)
    (V : Word A (j^2) → Direction) (z : κ) :
    let O := u.output z true - u.output z false
    |PowerSeries.coeff k (Lag.observed S₀ B r.val O
      ((S₀).transfer 0 i (signal h Q k σ V)) i)| ≤ (U₀+U₀)*rate₀^i ∧
    ∀ j' < i, ∀ b' o, o ≤ k →
      |PowerSeries.coeff o ((S₀).term B O j' i b')| ≤ (U₀+U₀)*rate₀^(i-j') := by
  have hp := u.stop (hj := hj) (t := t) c hσ hm ha.timely hz hG hβ hL V z
  have hb := ha.bounds r hr
  have hρ : 0 ≤ (d₀).rate B := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) a.a.pos.le
  exact Near.geometric hρ (hp true k le_rfl) (hp false k le_rfl) hb.1 hb.2
    (real_small (F := F) (r := r) (i := i) ha hσ hβ hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
