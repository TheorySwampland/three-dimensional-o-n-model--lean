module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Reading

/-! The centered, clipped insertion stays in the fixed interior region
used in every comparison of the last two lists. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Network.Eliminate (low)
open Network.Flow.Mark (Book)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Relay
open Relay.Layout (Context Readout wall precision)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp exp_pos)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i L n₀ D l k P s o : ℕ} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)}
    {θ A₀ C b₀ ε G Z D₀ M σ β χ H A₂ τ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : Flow.Frame κ} {b : Book κ} {h : Context K N j B n 0 R ρ F b ε r}
    {α : Sensor A 0 L}
    {lab : Fin 2 → A → ℝ} {E : ℤ → Expansion ℕ A X} {x : X}
    {g : ℕ → Readout A ℝ m N j ρ} {a : Fund ν b D₀ A₀ C b₀ B}
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
open Relay.Record (signal)
variable [MeasurableSingletonClass A]
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj

open TreeJet (report table Baseline)
attribute [local instance] Panel.finite
variable {hb : Baseline E s (-(j:ℤ))}

local notation "U₀" => boundary m N j R (Layout.level F.ratio r n)
local notation "Q₁" => table (U := E) (s := s) (n := -(j:ℤ)) hb (Layout.domain m j) x

theorem signal_guard (c : Certificate d₀ hν h α Q₁ f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (V : Word A (j^2) → Direction) :
    TreeJet.Guard k (Arm.test σ k j) U₀ (signal h Q₁ k σ V) (6*exp (σ*j)) := by
  let T : (↥(Layout.domain m j) → A) → (↥(Layout.initial 0 j) → A) :=
    Meet.Reading.project (Certificate.accessible h)
  let Y := Truncate.restricted 0 (Truncate.cut k (exp (σ*j)) ∘ V)
  have hQ : (Q₁).Faithful (Kernel.reveal T) k (Arm.test σ k j) (precision a.u) (d₀).η :=
    c.first_faithful
  have hf : ∀ y, testNorm k (Arm.test σ k j) (Y y) ≤ exp (σ*j) :=
    Truncate.bound_restricted (exp_pos _).le (TreeJet.test_le hσ k j) (exp_pos _).le V 0
  have hc := Certificate.small d₀
  have hy := Truncate.bounded hQ (Layout.precision_pos a.u).le hc (c.precision.trans hc)
    Y (exp_pos _).le hf
  have he : signal h Q₁ k σ V = report (Kernel.reveal T) (Truncate.signal Q₁ T Y) :=
    Truncate.centered Q₁ T Y
  have hl : TreeJet.Located (Kernel.reveal T) U₀ :=
    (Relative.uses h.plan h.interior α (Nat.zero_le _)).mono (contains (h.plan.zone n le_rfl))
  rw [he]
  exact hl.guard _ (mul_nonneg (by norm_num) (exp_pos _).le) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
