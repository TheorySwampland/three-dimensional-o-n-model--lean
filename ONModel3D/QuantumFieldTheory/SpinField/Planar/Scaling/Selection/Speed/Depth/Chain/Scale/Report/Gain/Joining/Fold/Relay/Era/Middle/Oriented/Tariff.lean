module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Zone

/-! Calibrate an arbitrary bounded two-point readout and its offset with a single terminal sensor. -/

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
open Relay.Layout (Context Readout wall)
open Relay.Relative (Certificate Resolution Accuracy)
open Relay.Clock (Fund Budget OnTime)
open Real (exp)
open scoped Classical Topology Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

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
    {t : Budget a.u k l 2 σ} {hj : 1 ≤ j}

open Recovery.Letter (Word)
open Relay.Record (signal)
variable [Nonempty A] [MeasurableSingletonClass A]
    {f : ℕ → Readout A Direction m N j ρ}

local notation "d₀" => t.fee (Arm.test σ k j) j hj

open TreeJet (report fare_reference)
open Layout (level height)
attribute [local instance] Panel.finite

variable {I : Type} [Fintype I] {T : Kernel (↥(Layout.domain m j) → A) I}
    {U : Set Site} {j₀ : ℕ} {v : I → Direction}

local notation "Y" => h.plan.panel h.interior α
local notation "Z₀" => TreeJet.Layout.outer m (j^N) (Relay.Layout.height R (Relay.Layout.level F.ratio r n)) p
local notation "S₁" => h.system Q f g


local notation "U₀" => (StatisticalMechanics.move p
  (box (Layout.height R (Layout.level F.ratio r n))) : Set Site)
local notation "χ₀" => Layout.precision a.u

theorem tariff (c : Certificate d₀ hν h α Q f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hN : 2 ≤ N) (hh : 2 ≤ j)
    (u : TreeJet.Entry.Bundle K j (2 * TreeJet.Entry.cost 2 j) U₀ᶜ T) :
    (∀ (w : I → Direction) (H : ℝ), 0 ≤ H → (∀ i, testNorm k 1 (w i) ≤ H) →
      ∀ q ≤ k, Rated S₁ d₀ (Y n) (report T w) q (price d₀ H) H) ∧
    (∀ (w : I → Direction) (H : ℝ), 0 ≤ H → (∀ i, testNorm k 1 (w i) ≤ H) →
      ∀ i, testNorm k 1 (offset Q T w i) ≤ (3+χ₀)*H*exp (σ*j)) := by
  obtain ⟨hl,hf,hQ⟩ := paired_cost h (le_refl n) α c.budget c.stable hN hh u (zone h).1
  have hχ := (Layout.precision_pos a.u).le
  refine ⟨?_,fun _ _ hH hv i => offset_bound hσ hH hv hQ hχ
    (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.positive.le) (Nat.cast_nonneg _))) i⟩
  intro w H hH hv q hq
  have ht : Rated S₁ d₀ (Y n) (report T w) k (price d₀ H) H := by
    refine Rated.reported hl hH (zero_le_one.trans a.u.forward.1) (fun i =>
      (TreeJet.norm_scale (Real.exp_pos _).le (TreeJet.test_le hσ k j) k _).trans (hv i)) hf hχ ?_
    intro y
    rw [h.plan.reference h.interior α (le_refl n)]
    exact fare_reference _ _ hν c.measured _ (h.plan.wall_pos L (Nat.sub_le n 1))
      a.u.forward (h.plan.housed h.interior α (le_refl n)) _ y
  refine ⟨hq,ht.local_nonneg,ht.guard,?_⟩
  intro y z h₁ h₂
  exact (test_le hq _ _).trans (ht.report_bound y z h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Oriented
end
