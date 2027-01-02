module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Evaluate the centered and truncated observation at every stopping radius in the arm, including its two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open TreeJet (Kernel Model Measured Residual Transferable StableLaw)
open Network
open Network.Eliminate (low)
open Relay.Layout (Context Readout wall level precision Leg)
open Real (exp)
open scoped Classical Topology Matrix

attribute [local instance] Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "Y" => h.plan.panel h.interior P
local notation "χ" => precision t.u
local notation "S₀" => h.system Q f g

open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)

namespace Certificate

variable (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)
include c

variable {O : (↥(Layout.domain m j) → A) → Direction}
    {σ H₁ H₀ K₁ K₀ E₁ E₀ : ℝ} {l : ℕ}

theorem stop (hi : i ≤ n) (hσ : 0 < σ) (ht : t.r = Arm.test σ t.k j)
    (hm : l+i ≤ t.m) (hl : 6*exp (σ*j) ≤ t.B^l)
    (V : Word A (j^2) → Direction)
    (ho : Rated S₀ t (Y i) O t.k K₁ H₁) (hp : t.Paid K₁ H₁ E₁)
    (hs : Rated S₀ t (Y i) O 0 K₀ H₀) (hp₀ : t.Paid K₀ H₀ E₀) :
    ∀ o ≤ t.k, Lag.Terminal S₀ B r.val O
      (Relay.center Q ((Truncate.cut t.k (exp (σ*j)) ∘ V) ∘
        crop (z := p) (W := box (j^2)) (accessible h))) i o (t.rate B)
      (exp (σ*j)*(r.val^3*t.top K₁ (6*exp (σ*j)) E₁*t.rate B^i))
      (exp (σ*j)*t.cut K₁ E₁) (t.cut K₀ E₀) 0 := by
  have hr : 0 ≤ t.r := by rw [ht]; exact (Real.exp_pos _).le
  have hu : t.r ≤ 1 := ht.trans_le (TreeJet.test_le hσ _ _)
  let E₀' := exp (σ*j)
  let u : (↥(Layout.domain m j) → A) → (↥(Layout.initial p j) → A) :=
    Meet.Reading.project (accessible h)
  let X : (↥(Layout.initial p j) → A) → Direction :=
    Truncate.restricted p (Truncate.cut t.k E₀' ∘ V)
  have hX : ∀ x, testNorm t.k t.r (X x) ≤ E₀' :=
    Truncate.bound_restricted hr hu (Real.exp_pos _).le V p
  have hp' : (Y 0).kernel = Kernel.reveal u := rfl
  have hf : TreeJet.Located (Y 0).kernel (Y 0).region :=
    uses h.plan h.interior P (Nat.zero_le _)
  rw [Truncate.placed (z := p) (n := j^2) (accessible h)]
  exact Route.stopped (A := A) (V := Layout.domain m j) (S := S₀)
    (d := t) (O := O) (B := B) (R := r.val) (j := j) (m := l) (δ := χ)
    (D := E₀') c.route hi (Nat.cast_nonneg B) r.property.le hσ ht hm
    u hp' hf c.first_faithful (Layout.precision_pos t.u).le (small t)
    (c.precision.trans (small t)) X (Real.exp_pos _).le hl hX ho hp hs hp₀

end Certificate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
