module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Certificate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Arm

/-! Reduce a complete measured arm to raw readings with separate clock values for the bridge and the lower Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

open Filter Critical Finset NonGaussian Reference WordJet TreeJet Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Relay.Layout (Context Readout)
open Relay.Relative (Certificate)
open Relay (Fee)
open scoped Classical Topology Matrix

attribute [local instance] Relay.Panel.finite
set_option maxRecDepth 4096
set_option maxHeartbeats 1750000

variable {A κ : Type} [Fintype A] [Nonempty A] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N j B n i L n₀ D : ℕ} {p : Site} {R ρ r : Spacing} {K : Channel (width m) A}
    {Λ : FieldLaw 2} {Δ w : ℝ} [FiniteDimensional ℝ (low Λ Δ w)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ w)} {δ θ A₀ C b₀ ε : ℝ}
    {F : Flow.Frame κ} {t : Fee κ} {hν : IsFreeBoundaryState betaChi t.ν}
    {h : Context K N j B n p R ρ F t.book ε r}
    {P : Sensor A 0 L} {Q : Model (↥(Relay.Layout.domain m j) → A)}
    {f : ℕ → Readout A Direction m N j ρ} {g : ℕ → Readout A ℝ m N j ρ}

local notation "S₀" => h.system Q f g

variable (c : Certificate t hν h P Q f g e D n₀ θ A₀ C b₀ δ)

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N₁ : Flow.Tuning κ} {r₁ : ℕ} {o : F.Tables} {V₁ : Flow.Family → ℝ}
    {B₁ : F.Solvable ι N₁ r₁ o V₁} {u : Flow.Wide}
    {l k M b s E : ℕ} {K₁ H : ℝ} {x : X} {w₁ : ℕ → ℝ}

open Selection.Path Selection.Path.Series Meet
open Reconcile.Projection (words changePrice)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R₁ : Family ℕ X (Resolvent.Sequence (X × (Y →L[ℝ] ℝ)))}
    {p₁ : Family ℕ X (Table.Map F.Tone)}

local notation "θ₁" => Lag.Clock.sample R₁ p₁ s k

include c in
theorem actual (he : F.ends = t.book.ends) (hn : 2*depth w₁ b s ≤ n) (hp : F.Paid N₁ F.bound)
    (hK : 0 ≤ K₁) (hH : 0 ≤ H) (hw : 0 ≤ w₁ s)
    (hz : fee F w₁ b k s * w₁ s^E ≤ 1)
    (hr : changePrice κ k (K₁+5) (H+1) * (fee F w₁ b k s * w₁ s^E) ≤ w₁ s^(M+2))
    (hs : ∀ l < 2*depth w₁ b s, Regular B₁ u l k θ₁ x K₁ H)
    (hh : ∀ l < 2*depth w₁ b s, ∀ m, m = 0 ∨ m = l+1 → ∀ a d, ∀ q ≤ k,
      |PowerSeries.coeff q (Ladder.raw h Q f g (n-(l+1)) m a d) -
        PowerSeries.coeff q (words o u l θ₁ x (F.bridge a d m))| ≤ w₁ s^E) :
    Relay.Era.Delay.Timed B₁ u R₁ p₁ w₁ b s k M x S₀ B n := by
  intro l hl q hq a d
  have hi : n-(l+1) < n := by omega
  have ht := valid c he hi
  rw [Relay.Era.arm,term h Q f g he (show n-(l+1)+(l+1) = n by omega)]
  exact ((hs l hl).compare hp (Ladder.raw h Q f g (n-(l+1))) hl ht hK hH
    (pow_nonneg hw E) hz (hh l hl) hq a d).trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
