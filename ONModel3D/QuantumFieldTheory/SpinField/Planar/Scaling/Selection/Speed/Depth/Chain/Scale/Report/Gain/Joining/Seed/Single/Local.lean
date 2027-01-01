module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Marginal
import Mathlib.Tactic.Positivity

/-! Use the same terminal entropy bound on every unobserved tile
of the original input volume. Already supplied tiles have zero
variation and require no entropy estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Issue (source)
open Raw (Draw Weight Evidence)
open Layer.Sensor (board pins)
open Spot (panel station)
open Recovery.Letter (Word)
open Frontier.Letter.Physical (extract)
open March (Zone Legal Inside Closed)

variable {m n ℓ v R d : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {g : Scene L ℓ 0 v R o σ}
    {B U : Type} {b : U → B} {s : List (History.Stage (Word B m × U))}
    {mask : Issue L s.length → Prop}
    {D : Frontier.Layout (Query L s.length ℓ 0 v R o)}
    {Z : Zone (g.mesh mask).balls}
    {F J : Evidence (L.State B U)} {l r : ℝ}
    {u : Query L s.length ℓ 0 v R o}
    {h : Sweep.State (Query L s.length ℓ 0 v R o)}
    {i : L.Index}

open NonGaussian Carrier
open UniqueCFT.Report (Law)
open Joining.Experiment (Rows Prices)
open Frontier.Letter.Physical (feed_zero)
open Raw.Exchange (Carries original_carries tilt_carries)
open scoped ENNReal

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {ρ : Tier.Route B (Word B m)} {J₀ : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    (rw₀ : Rows L B) (t : Balance.Track B ρ J₀ b G)
    (p : Prices L B) (hξ : IsFreeBoundaryState betaChi ξ)

local notation "trial" => (rw₀.volume t p hξ)

open Real (exp)
open Frontier.Letter.Physical (indexDecidable)
attribute [local instance 2000] indexDecidable

variable {C : ℕ} {κ δ δ₀ A c θ : ℝ} {p₁ : Reference.Letters B}
    {Q : Recovery.Letter.Sensor B 0 ℓ}

set_option maxHeartbeats 700000 in
theorem local_price (g : Scene L ℓ 0 v R o σ)
    (u : Query L s.length ℓ 0 v R o) (J : Evidence (L.State B U))
    (ht : 16 ≤ R) (f : ↥(box C) → Pixel L)
    (hf : ∀ x, L.slot (.inl (f x)) = x.val) (hi : Function.Injective f)
    (hr : ∀ η i, rw₀.sensor (f i).1 (f i).2 (LayerBridge.Exterior.read L.region η) = Q.read η i.val)
    (hw : StatisticalMechanics.move (L.slot (source u.val)) (box R) ⊆ box C)
    (hp : Scene.BasePrice ξ δ₀ A c) (ha : 0 < A) (hq : Reported ξ p₁ Q κ δ)
    (hd : δ ≤ δ₀) (hh : 0 < θ) :
    (∫ x, ((spots g J (initial σ J) u).probe σ b s (trial).base).hit θ x ∂(trial).base.law) ≤
      8/θ*(A*(1+(R:ℝ))^2*exp (-(c*R))) := by
  let V : Weight L.region (L.State B U) := (trial).base
  change (∫ x, ((spots g J (initial σ J) u).probe σ b s V).hit θ x ∂V.law) ≤ _
  by_cases hz : Stored σ J (source u.val)
  · have h : (spots g J (initial σ J) u).home ∈ (spots g J (initial σ J) u).past :=
      known g hz
    have hzero : ((spots g J (initial σ J) u).probe σ b s V).hit θ = fun _ => 0 :=
      funext (zero (w := V) (b := b) (σ := σ) _ h hh)
    rw [hzero]
    rw [integral_zero]
    positivity
  rw [unknown g hz]
  obtain ⟨p₀,he⟩ : ∃ p₀, u.val = .inl p₀ := by
    rcases u with ⟨p|⟨z,a⟩,h⟩
    · exact ⟨p,rfl⟩
    exact (Nat.not_succ_le_zero _ h.1).elim
  rw [he] at hw
  exact g.terminal_hit t p.atLayer 0 hξ he 1 (initial σ J) ht le_rfl f hf hi hr hw hp hq hd hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
