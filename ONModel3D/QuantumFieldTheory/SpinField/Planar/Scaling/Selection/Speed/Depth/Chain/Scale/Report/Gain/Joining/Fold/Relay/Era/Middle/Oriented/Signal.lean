module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Reading
import Mathlib.Tactic.Linarith

/-! Localize the centered clipped insertion on the last panel before testing either directed reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented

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
    {t : Budget a.u k l M σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
open Relay.Record (signal)
variable [Nonempty A] [MeasurableSingletonClass A]
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj

open TreeJet (report fare_reference)
open Layout (level height)
attribute [local instance] Panel.finite


open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
local notation "Z₀" => Layout.height R (Layout.level F.ratio r n)

theorem signal_price (hσ : σ ≤ 1) (hj : 7 ≤ j) :
    exp (σ*j)*(6*exp (σ*j)) ≤ exp (4*j) := by
  have h₁ : 6 ≤ exp ((2:ℝ)*j) := by
    have hj' : (7:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hj',Real.add_one_le_exp (2*j)]
  have ht := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (σ*j)).le) (Real.exp_pos (σ*j)).le
  refine ht.trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg (α := ℝ) j)]

omit [Nonempty A] in
theorem signal_guard (c : Certificate d₀ hν h α Q f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hs : σ ≤ 1) (hh : 7 ≤ j) (V : Word A (j^2) → Direction) :
    TreeJet.Guard k 1 (StatisticalMechanics.move p (box Z₀) : Set Site)
      (signal h Q k σ V) (exp (4*j)) := by
  let U : (↥(Layout.domain m j) → A) → (↥(Layout.initial p j) → A) :=
    Meet.Reading.project (Certificate.accessible h)
  let Y := Truncate.restricted p (Truncate.cut k (exp (σ*j)) ∘ V)
  have hQ : Q.Faithful (Kernel.reveal U) k (Arm.test σ k j) (precision a.u) (d₀).η :=
    c.first_faithful
  have hy : ∀ y, testNorm k (Arm.test σ k j) (Y y) ≤ exp (σ*j) :=
    Truncate.bound_restricted (Real.exp_pos _).le (TreeJet.test_le hσ k j) (Real.exp_pos _).le V p
  have hc := Certificate.small d₀
  have ht := Truncate.bounded hQ (Layout.precision_pos a.u).le hc (c.precision.trans hc)
    Y (Real.exp_pos _).le hy
  have he : signal h Q k σ V = report (Kernel.reveal U) (Truncate.signal Q U Y) :=
    Truncate.centered Q U Y
  rw [he,Kernel.report_reveal]
  refine ⟨(Real.exp_pos _).le,?_,?_⟩
  · intro x₁ x₂ hx
    apply congrArg (Truncate.signal Q U Y)
    funext i
    apply hx
    have hZ : j^2 ≤ Z₀ := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
      (h.plan.zone n le_rfl).inserted
    exact (mem_move_box _ _ _).mpr (((mem_move_box _ _ _).mp i.property).trans
      (Nat.cast_le.mpr hZ))
  intro y
  exact (Expense.restore hσ k j _).trans ((mul_le_mul_of_nonneg_left
    (ht (U y)) (Real.exp_pos _).le).trans (signal_price hs hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
