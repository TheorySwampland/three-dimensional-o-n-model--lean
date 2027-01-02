module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Radius

/-! Rate an arbitrary distant product at the top cut by its own reading price, including degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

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
variable [Nonempty A] [DecidableEq κ] [MeasurableSingletonClass A]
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

def price (d : Fee κ) (H : ℝ) := (1+precision d.u)*(H*d.u.M₀)

theorem fare (c : Certificate d₀ hν h α Q f g e D n₀ θ A₀ C b₀ a.δ)
    (hσ : 0 < σ) (hj₀ : j₀ ≤ j)
    (u : TreeJet.Entry.Bundle K j₀ (j₀ * TreeJet.Entry.cost 1 j₀) U T)
    (hz : U ⊆ (Z₀ : Set Site)ᶜ) (hH : 0 ≤ H) (hv : ∀ i, testNorm k 1 (v i) ≤ H) :
    ∀ q ≤ k, Rated S₁ d₀ (Y n) (report T v) q (price d₀ H) H := by
  obtain ⟨hl,hf⟩ := stable h (le_refl n) α c.budget c.stable hj₀ u hz
  have ht : Rated S₁ d₀ (Y n) (report T v) k (price d₀ H) H := by
    refine Rated.reported hl hH (zero_le_one.trans a.u.forward.1) (fun i =>
      (TreeJet.norm_scale (Real.exp_pos _).le (TreeJet.test_le hσ k j) k _).trans (hv i)) hf
      (Layout.precision_pos a.u).le ?_
    intro w
    rw [h.plan.reference h.interior α (le_refl n)]
    exact fare_reference _ _ hν c.measured _ (h.plan.wall_pos L (Nat.sub_le n 1))
      a.u.forward (h.plan.housed h.interior α (le_refl n)) _ w
  intro q hq
  refine ⟨hq,ht.local_nonneg,ht.guard,?_⟩
  intro w a₁ ha he
  exact (test_le hq _ _).trans (ht.report_bound w a₁ ha he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
