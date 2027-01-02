module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Schedule

/-! Use the terminal rate and the true magnetic column estimates on exactly the same system, at every order through the prescribed degree. -/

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
    {F : Flow.Frame κ} {b : Book κ}
    {α : Sensor A 0 L}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x y : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {hp : ‖(0:Site)‖ ≤ width m} {t : Budget a.u k l M σ} {hj : 1 ≤ j}


open Recovery.Letter (Word)
open Relay.Record (Row signal)
open TreeJet (Baseline Consistent table)
open Lag.Axis (scale field)
open PowerSeries (coeff)

local notation "r₀" => scale F (0+n*F.long) j
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]
    {h : Context K N j B n 0 R ρ F b ε (Lag.Axis.scale F (0+n*F.long) j)} {hU : Baseline E s (-(j:ℤ))}
    {q₁ q₀ : Letters A} {f₁ : ℕ → Readout A Direction m N j ρ} {g₁ : ℕ → Readout A ℝ m N j ρ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word A (j^2) → Direction}

local notation "Q₀" => table (U := E) (s := s) (n := -(j:ℤ)) hU (Layout.domain m j) x
local notation "d₀" => t.fee (Arm.test σ k j) j hj
local notation "S₀" => h.system Q₀ f₁ g₁
local notation "X₀" => signal h Q₀ k σ (V s j x y)
local notation "Y₀" => field F b (fun s j u => Lag.insertMarked lab E s j u (V s j)) s x y

variable {d : ℕ}

theorem control (c : Certificate d₀ hν h α Q₀ (fun i => Compare.lift (g i)) g e
      D n₀ θ A₀ C b₀ a.δ)
    (c₁ : Certificate d₀ hν h α Q₀ f₁ g₁ e D n₀ θ A₀ C b₀ a.δ)
    (hrow : ∀ i, ∀ hi : i ≤ n, ∃ u : Row (Live.half a) hν h hi hp α Q₀ lab E s x
      k P Z G β σ H A₂ τ (g i), u.fine = f₁ i ∧ u.child = g₁ i ∧
        Restore.Terminal.Exact h hi hp Q₀ lab q₁ q₀ u.child u.parent)
    (hc : Consistent E s (-(j:ℤ))) (hH : 0 ≤ H) (hσ : 0 < σ)
    (hs : StableLaw K D j k (Arm.test σ k j) (precision a.u) (exp (-A₂*j)) Q₀)
    (ha : Schedule a t m d j G Z H A₂) (hm : j+n ≤ l*j)
    (hr : (r₀).val ≤ B*(j:ℝ)^d) (hv : ∀ i ≤ n, (B:ℝ)^i*(r₀).val ≤ (width m:ℝ)^j)
    (ht : Epoch.Returns Q₀ k (V s j x y) σ (1+a.u.l*H) (Record.accuracy m σ))
    (hy : MeasuredLevels n j k F Y₀ σ) :
    Compared S₀ B (r₀).val X₀ n j k F Y₀ ∧
    ∀ z : κ, Estimate S₀ B (r₀).val ((S₀).outside n z) X₀ n k
      ((B:ℝ)^3*a.a.r) (exp (4*σ*j)) := by
  have h₀ := readback (e := e) (a := a) (V := V) (y := y) (t := t) (hj := hj)
    c hrow hc hH hσ hs ha.release hv ht
  refine ⟨h₀,fun z => ?_⟩
  obtain ⟨u,hf,hg,_⟩ := hrow n le_rfl
  have hl := u.measured.child
  have hz := u.measured.child_zero
  rw [hf,hg] at hl hz
  have h₁ := terminal (a := a) (t := t) (hj := hj) c₁ hσ hm ha.timely hl hz (V s j x y) z
  obtain ⟨h₂,h₃⟩ := ha.bounds r₀ hr
  have hρ := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 3) a.a.pos.le
  exact estimate hρ h₁ h₂ h₃ (scalar_le hσ (Real.exp_pos _).le h₃)
    (fun i hi => hy.bound h₀ ha.absorb i hi.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
