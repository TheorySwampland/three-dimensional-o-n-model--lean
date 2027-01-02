module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Entry

/-! Obtain a uniform labelled comparison for both lengths at every lower stop. The choice of depth precedes the choice of the physical measurement rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed

open Critical Filter Finset Network Reference Real WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words code fill)
open Magnetic.Word.Geometry (Ready Margin)
open Rebase (price probeAt)
open Magnetic.Word.Layer (chart load)
open Meet.Weight (actual threshold)
open scoped Classical

variable {X κ A : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] [DecidableEq κ]
    {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {m k s j s' l : ℕ} {g : Filter ℕ} {N : ℕ → ℕ} {Z w J : ℕ → ℝ}
    {ε β C D K c H C₀ η μ σ δ : ℝ}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {T : FormalMultilinearSeries ℝ X X}

local notation "P" => Endpoint.length F + Endpoint.length F

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (Baseline table StableLaw)
open Relay.Layout (Readout domain)

variable [Nonempty A] {B m₁ n i : ℕ} {K₀ : Channel (width m) A} {R₀ ρ r₀ : Spacing}
    {h : Relay.Layout.Context K₀ m₁ j B n 0 R₀ ρ F b ε r₀}
    {f : ℕ → Readout A Direction m m₁ j ρ} {v₀ : ℕ → Readout A ℝ m m₁ j ρ}
    {x : X} {E : ℝ} {hb : Baseline U s (-(j:ℤ))}

local notation "Q₀" => table hb (domain m j) x

open Actual
open Depth (move)
open Duration (offset)
open Reconcile.Projection (words tick)
open Meet (depth)

variable [TopologicalSpace A] [DiscreteTopology A]
    {R : ℕ → FormalMultilinearSeries ℝ X (Meet.Resolvent.Sequence (X × Test.Dual A))}
    {o : F.Tables} {u : Network.Flow.Wide} {h₀ q b₀ M : ℕ}
    {h₁ : Relay.Layout.Context K₀ m₁ j B n 0 R₀ ρ F b ε (Lag.Axis.scale F (0+n*F.long) j)}

open Meet (PositiveScale)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6100 in
theorem finite (hf : Network.Flow.Fit F) (he : F.ends = b.ends)
    {ξ : ℝ} (hp : Network.Flow.Slot.Placement F ξ) (h₈ : 8 < F.period)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hr : Meet.Trajectory.Growth g (fun s => Meet.Trajectory.layer (R s)))
    (hR : ∀ s, R s 0 = 0)
    (hL : ∀ᶠ s in g, Line w J U R s k)
    (hS : Scale g (Meet.Weight.actual w J) (Meet.Weight.threshold w J) m k lab U p b ε u.val V)
    (hP : ∀ s j y z, List.Perm y z → p s j y = p s j z)
    (o : F.Tables) (b₀ M : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ s in g, let j := depth w d s
      ∀ {m₁ n : ℕ}
        (h : Relay.Layout.Context K₀ m₁ j B n 0 R₀ ρ F b ε (Lag.Axis.scale F (0+n*F.long) j))
        (hb : Baseline U s (-(j:ℤ))) (x : X), ‖x‖ ≤ 1 →
      ∀ f : ℕ → Readout A Direction m m₁ j ρ,
      ∀ v₀ : ℕ → Readout A ℝ m m₁ j ρ,
      Reading h (table hb (domain m j) x) f lab U s x k → 2*depth w b₀ s ≤ n →
      ∀ l < 2*depth w b₀ s, ∀ h₀, h₀ = 0 ∨ h₀ = l+1 → ∀ y z, ∀ q ≤ k,
      |coeff q (Ladder.raw h (table hb (domain m j) x) f v₀ (n-(l+1)) h₀ y z) -
        coeff q (words o u l (Lag.Clock.sample R V s k) x (F.bridge y z h₀))| ≤ w s^M := by
  have hv := visits hf h₈ hw hJ hu hn hr hR b₀ M hS
  filter_upwards [hv] with d hd
  filter_upwards [hd,hL,(Coupling.graph_room hw hJ).interior d] with s hs ht hj
  dsimp only
  intro m₁ n h hb x hx f v₀ hm hn' l hl h₀ h₁ y z q hq
  exact entry hf he hp hm hx hP ht hj (show n-(l+1)+(l+1) = n by omega) h₁
    v₀ o y z (hs l hl y z h₀ h₁) (pow_nonneg (hn s) M) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed
end
