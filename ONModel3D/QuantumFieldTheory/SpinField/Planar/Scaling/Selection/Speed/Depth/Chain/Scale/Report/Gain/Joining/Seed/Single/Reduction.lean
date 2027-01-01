module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Separate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Read a product of top marks under the small-radius mesh.
One reduction of the power absorbs the fixed packing factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Layer.Issue (source)
open Layer (Pixel)
variable {m n ℓ v R k : ℕ} {L : Layout m} {o : Space}
    {B U : Type}
local notation "L₁" => L.grow (k+1)
local notation "w" => Layout.radius m ℓ (k+1)
local notation "T₀" => Query L n (w) 0 v R o
local notation "T₁" => Query (L₁) n ℓ (k+1) v (8*R) o

open LayerBridge.Exterior (read)
open Shield.Lattice (Scene)
open Frontier.Letter.Physical (common)
variable {σ : Layer.Sensor L} {σ₁ : Layer.Sensor ((L.grow (k+1)))}
    {g : Scene L ((Layout.radius m ℓ (k+1))) 0 v R o σ}
    {g₁ : Scene ((L.grow (k+1))) ℓ (k+1) v (8*R) o σ₁}
    {mask : Issue L n → Prop} {mask₁ : Issue ((L.grow (k+1))) n → Prop}
    {u : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o)} {d : ℕ}

variable {I : Finset ((Query L n ((Layout.radius m ℓ (k+1))) 0 v R o))} {k₀ last : ℕ} {α δ β : ℝ}
local notation "c₀" => (fun u : T₀ => point L (w) 0 (source u.val))
local notation "c₁" => (fun u : T₁ => point (L₁) ℓ (k+1) (source u.val))

open Frontier (Bounded)
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o) → X → ℝ}

theorem reduce (c : Choice (8*R) (ranks n (8*R)) k₀ α δ β)
    (hd : 0 < δ) (he : 39304 ≤ (R:ℝ)^(δ/2))
    (hg : ∀ i, Bounded (a i)) (hs : (I : Set _).Pairwise (g.mesh mask).apart)
    (hb : ∀ S ⊆ I, I.card ≤ S.card * 39304 → Frontier.Batch (course (folder c g₁.positive g₁.raised mask₁) 1 last) 0
        (S.map up) → Frontier.moment μ a S ≤ gain (8*R:ℕ) δ ^ S.card) :
    Frontier.moment μ a I ≤ gain R (δ/2) ^ I.card := by
  let p : T₀ → Space := fun i => (40:ℝ)⁻¹ • (c₀) i
  have hu (i j) : dist (p i) (p j) = (40:ℝ)⁻¹*dist ((c₀) i) ((c₀) j) := by
    exact (dist_smul₀ (40:ℝ)⁻¹ _ _).trans (congrArg (· * _) (Real.norm_of_nonneg (by norm_num)))
  refine retain (f := p) (Nat.cast_pos.mpr g.large) he hg ?_ ?_
  · intro i hi j hj hn
    have hx := apart hs hi hj hn
    unfold Apart at hx ⊢
    rw [hu]
    linarith only [hx]
  intro S hS hx hc
  refine (hb S hS hc (roots (g₁ := g₁) (mask₁ := mask₁) (last := last) c ?_)).trans (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _)
  · intro i hi j hj hn
    have hz := hx hi hj hn
    unfold Apart at hz ⊢
    rw [hu] at hz
    linarith only [hz]
  exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega : R ≤ 8*R)) hd.le) zero_le_two))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
