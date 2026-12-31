module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Valid
import Mathlib.Tactic.Positivity

/-! Apply the actual valid run to every nonterminal vertex, including
a nominal repetition of the already given coarse letter. Both
prediction errors are uniform in the depth of the restart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open Carrier MeasureTheory NonGaussian
open UniqueCFT.Report (Law)
open Experiment (Rows PricesAt Independent)
open Frontier.Letter.Physical (indexDecidable below below_closed below_pairwise mem_below
  independent originalAt daughterLaw feed_mean)
open Carrier.Balance (Image attach)
open LayerBridge.Exterior (read)
open Lottery (Table family full Factors)

variable [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {N k ℓ : ℕ} {P : Recovery.Letter.Sensor (Word B m) 0 ℓ}
    {a : Stage (Word B m × U)} {δ : ℝ}


open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open History (atIndex)
variable {s₀ : List (Stage (Word B m × U))} {j₀ : Fin s₀.length}
    {q : Spot L s₀.length} {θ : ↥(box N) → ↥L.nodes}
    {i₀ : ↥(box N)} {t₀ : ℕ}

namespace Spot

open Frontier.Letter.Physical (Inner rimCost)
open Joining.Seed
open Passage.Cover (Canonical)
open Real (exp)


open Experiment (Placed ValidRun)
open Recovery.Layer.Band.Tree (grouped combine width_combine extent width_extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Frontier.Letter.Physical (at_leaf at_parent original_placed)

variable {h n : ℕ} {r : Rows L B} {κ : ℝ} {p : Reference.Letters B}
    {Q : Recovery.Letter.Sensor B 0 ℓ} {θ : ↥(box N) → ↥L.nodes}

variable {δ₀ A c θ₀ : ℝ} {Z R₀ H : Finset Site}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Pattern 2 L.region × L.State B U) (Pattern 2 L.region × L.State B U)]

structure Slice (q : Spot L s₀.length) (ha : ∀ z ∈ box N, (h,z) ∈ L.nodes)
    (i₀ : ↥(box N)) (t₀ : ℕ) : Prop where
  choice : q.home = .inr (roots ha i₀,none) ∨ ∃ j₀, Portion q j₀ (roots ha) i₀ t₀

theorem Slice.cheap {ha : ∀ z ∈ box N, (h,z) ∈ L.nodes}
    (h₁ : Slice q ha i₀ t₀) (hc : Disclosure (b ∘ Prod.snd) s₀) (σ : Sensor L)
    (τ : Balance.Track B ρ J b G) (z : PricesAt B m Z) (k : ℕ)
    (hν : IsFreeBoundaryState betaChi ν) (hs : Canonical B ρ J s₀)
    (hp : Grade.Price ν δ₀ A c) (hA : 0 < A) (hd : δ ≤ δ₀)
    (hr : ValidRun ν ρ κ δ n p Q) (hn : h ≤ n)
    (hl : L.Separate) (hg : ∀ z ∈ box N, Placed r ρ.kernel Q h z)
    (hw : ∀ j ∈ neighborhood R₀ \ R₀, index 0 (Layout.radius m ℓ (h+1)) j ∉ H)
    (ht : 16 ≤ t₀) (hT : StatisticalMechanics.move i₀.val (box t₀) ⊆ H)
    (hN : H ⊆ box N) (hh : 0 < θ₀) :
    Cheap (Inner.probe q σ b (r.restart τ z k hν).base R₀) θ₀ A c t₀ := by
  rcases h₁.choice with hq|⟨j₀,hq⟩
  · let w : Weight L.region (L.State B U) := (r.restart τ z k hν).base
    have he (x : Draw L.region (L.State B U)) :
        (Inner.probe q σ b w R₀).hit θ₀ x = 0 := by
      apply ite_eq_right
      change ¬ (θ₀/4 ≤ rimCost (Inner.probe q σ b w R₀) x)
      rw [q.signal σ b w hq]
      exact not_le.mpr (by positivity)
    change Cheap (Inner.probe q σ b w R₀) θ₀ A c t₀
    unfold Cheap
    simp only [q.signal σ b w hq,he,integral_zero]
    constructor <;> positivity
  obtain ⟨P,hP,hread⟩ := placed_sensor hr ha hn hg
  exact hq.cost hc σ τ z k hν hs hp hd hP hl (fun _ _ => rfl) (roots_inj ha)
    (fun j => original_placed (z := roots ha j) (hg j j.property))
    hread hw ht hT hN hh

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
