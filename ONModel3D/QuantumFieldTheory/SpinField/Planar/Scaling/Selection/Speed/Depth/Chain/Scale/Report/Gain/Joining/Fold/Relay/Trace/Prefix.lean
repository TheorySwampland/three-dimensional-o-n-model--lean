module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Stop
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Stop the calibrated arm on its own terminal ring, retaining the chosen coefficients, the physical kernel and the original free reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor Word)
open Network.Eliminate (low)
open TreeJet (Kernel Model)
open Relay.Layout (Context Readout precision)
open Relay.Relative (Certificate)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Real (exp)
open PowerSeries (coeff)
open scoped Classical Topology

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε σ α M H : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "Y" => h.plan.panel h.interior P
local notation "χ" => precision t.u
local notation "S₀" => h.system Q f g

theorem stop (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)
    (hi : i ≤ n) (hB : 1 ≤ B) (hσ : 0 < σ) (ht : t.r = Arm.test σ t.k j)
    (hm : j+i ≤ t.m) (hl : 6*exp (σ*j) ≤ t.B^j) (hp : t.Paid 1 0 1)
    (hu : t.rate B ≤ 1) (ha : Allowance t j i r.val σ α M H)
    (V : Word A (j^2) → Direction)
    (hX : ∀ a < i, ∀ b, ∀ l ≤ t.k,
      |coeff l ((S₀).column B r.val (Relay.center Q ((Truncate.cut t.k (exp (σ*j)) ∘ V) ∘
        crop (z := p) (W := box (j^2)) (Relative.Certificate.accessible h))) a b)| ≤ exp (α*j)) :
    Output Q (Y i) t.k t.r (volume B r.val i)
      (Relay.center Q ((Truncate.cut t.k (exp (σ*j)) ∘ V) ∘
        crop (z := p) (W := box (j^2)) (Relative.Certificate.accessible h)))
      (exp (H*j)) (exp (-M*j)) (exp (4*α*j)) := by
  have hr : 0 ≤ t.r := by rw [ht]; exact (Real.exp_pos _).le
  have hv : t.r ≤ 1 := ht.trans_le (TreeJet.test_le hσ _ _)
  let u : (↥(Layout.domain m j) → A) → (↥(Layout.initial p j) → A) :=
    Meet.Reading.project (Relative.Certificate.accessible h)
  let X : (↥(Layout.initial p j) → A) → Direction :=
    Truncate.restricted p (Truncate.cut t.k (exp (σ*j)) ∘ V)
  have hV : ∀ x, testNorm t.k t.r (X x) ≤ exp (σ*j) :=
    Truncate.bound_restricted hr hv (Real.exp_pos _).le V p
  have hp' : (Y 0).kernel = Kernel.reveal u := rfl
  have hf : TreeJet.Located (Y 0).kernel (Y 0).region :=
    Relative.uses h.plan h.interior P (Nat.zero_le _)
  have hr' : 1 ≤ r.val := (by norm_num : (1:ℝ) ≤ 128).trans h.plan.start.large_radius
  rw [Truncate.placed (z := p) (n := j^2) (Relative.Certificate.accessible h)] at hX ⊢
  exact (signal c.route hi hp hm (Nat.one_le_cast.mpr hB) hr' hu (Real.exp_pos _).le
    hσ ht u hp' hf c.first_faithful (Layout.precision_pos t.u).le (Relative.Certificate.small t)
    (c.precision.trans (Relative.Certificate.small t)) X (Real.exp_pos _).le hl hV hX).mono
    ha.cap ha.error ha.mass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
