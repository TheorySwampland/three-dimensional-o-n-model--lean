module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Stride
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Buffer

/-! Pull back the larger marked moments along the actual projection.
Thinning retains enough marks to cover the full window. -/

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
open Raw (Draw Weight Evidence)
open Recovery.Letter (Word)
open Joining.Experiment.Layout (coercePattern coerce_measurable)
open Shield.Lattice (Scene)
open Frontier.Letter.Physical (common)
variable {σ : Layer.Sensor L} {σ₁ : Layer.Sensor ((L.grow (k+1)))}
    {g : Scene L ((Layout.radius m ℓ (k+1))) 0 v R o σ}
    {g₁ : Scene ((L.grow (k+1))) ℓ (k+1) v (8*R) o σ₁}
    {mask : Issue L n → Prop} {mask₁ : Issue ((L.grow (k+1))) n → Prop}
    {u : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o)} {d : ℕ}

local notation "X₀" => Draw L.region (L.State B U)
local notation "X₁" => Draw (Layout.region L₁) (Layout.State L₁ B U)
local notation "point₁" => point (L₁) ℓ (k+1)

open Frontier (Bounded)
open NonGaussian Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Joining.Experiment (Rows Prices)
open Joining.Experiment.Layout (coerce_read)
variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {b : U → B}
    {ρ : Tier.Route B (Word B m)} {J₀ : Word B m → Law U}
    {G : Balance.Book (Word B m) U}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    (rw₀ : Rows L B) (rw₁ : Rows ((L.grow (k+1))) B) (t : Balance.Track B ρ J₀ b G)
    (p : Prices L B) (hξ : IsFreeBoundaryState betaChi ξ)

local notation "trial" => (rw₀.volume t p hξ)
local notation "trial₁" => (rw₁.restart t p.atLayer k hξ)


open Real (exp)
variable {k₀ k' : ℕ} {δ β α α' : ℝ}
    {s : List (History.Stage (Word B m × U))}
    {mask₂ : Issue (L.grow (k+1)) s.length → Prop}
    (G₁ : Scene (L.grow (k+1)) ℓ (k+1) v (8*R) o σ₁)
    (c : Choice (8*R) (ranks s.length (8*R)) k₀ α δ β)
local notation "S" => Query L s.length (w) 0 v R o
local notation "F" => folder c G₁.positive G₁.raised mask₂
local notation "ε₀" => exp (-(β*(8*R:ℕ)))

def Renewed (G₁ : Scene (L.grow (k+1)) ℓ (k+1) v (8*R) o σ₁)
    (c : Choice (8*R) (ranks n (8*R)) k₀ α δ β)
    (mask : Issue (L.grow (k+1)) n → Prop) (d : ℕ) (b : U → B)
    (μ ν : Weight (L₁).region ((L₁).State B U)) : Prop :=
  ∀ f : T₀ → X₀ → ℝ, (∀ i, Nearby i (f i ∘ shrink L k b)) →
    (∀ i, Bounded (f i ∘ shrink L k b)) →
    (∀ i, (∫ x, f i (shrink L k b x) ∂ν.law) ≤ ε₀) →
    ∀ I : Finset (T₀), Frontier.Batch
      (Zoom.onPath (G₁.mesh mask) (Lattice.plan (folder c G₁.positive G₁.raised mask) 1
        (k+1+1-d) v) (Lattice.span (8*R:ℕ) (ranks n (8*R)) k₀)) 0 (I.map up) →
      Frontier.moment μ.law (enlarge b f) (I.map up) ≤ gain (8*R:ℕ) δ ^ I.card

set_option maxHeartbeats 1100000 in
theorem convey (g : Scene L (w) 0 v R o σ)
    (c' : Choice R (ranks s.length R) k' α' (δ/2) β)
    (he : k₀ = k'+120) (hd : 0 < δ) (hu : 39304 ≤ (R:ℝ)^(δ/2))
    (hv : 512*Lattice.span (8*R:ℕ) (ranks s.length (8*R)) k₀ ≤ v)
    (h : Joining.Experiment.Projects (trial₁) (trial) ((L.embedding k).project b))
    (hh : ∀ J : Evidence (L.State B U), ∀ i : S,
      (∫ x, ((spots g J (initial σ J) i).probe σ b s (trial).base).hit (theta R) x
        ∂(trial).base.law) ≤ ε₀)
    (hr : Renewed G₁ c mask₂ d b (trial₁).weight (trial₁).base) :
    Products k' g b s (trial).weight (trial).base (δ/2) := by
  have := Port.generated (Λ := L.region) (W := L.State B U)
  intro J I hI hn ht₀
  let f := Raw.hits (Spot.probes σ b s (spots g J (initial σ J)) (fun _ => (trial).base)) (theta R)
  have hb (i) : Bounded (f i) := Raw.Probe.bounded_hit _ _
  have hm (i) : Bounded (f i ∘ shrink L k b) :=
    mapped (a := trial₁) (e := trial) (u := (L.embedding k).project b)
      (coerce_measurable (L.region_eq _)) (hb i)
  have ha (i) : (∫ x, f i (shrink L k b x) ∂(trial₁).base.law) ≤ ε₀ := by
    have hx := clean rw₀ rw₁ t p hξ h (u := i) (a := f) (hb i)
    rw [enlarge_apply] at hx
    exact hx.trans_le (hh J i)
  have : IsProbabilityMeasure (Weight.law (Λ := L.region) (W := L.State B U) (trial).weight) :=
    (trial).weight_prob
  refine reduce (g₁ := G₁) (mask₁ := mask₂) (last := k+1+1-d) c hd hu hb hI ?_
  intro S₀ hS hx hs
  have ht := length_gain s.length R k'
  rw [← he] at ht
  have hf := length_paid (zero_lt_one.trans_le c'.big) ht hx hn
  refine (product rw₀ rw₁ t p hξ h (I := S₀) hb).symm.trans_le
    (hr f (fun i => nearby g _ i) hm ha S₀
      (Zoom.batch (financed G₁ c mask₂ hv ?_ hs) (fun _ => ?_)))
  · rwa [card_map]
  refine stride (zero_lt_one.trans_le c'.big) ht ht₀ hS hx (fun i => same i) ?_
  exact fun i => (mul_le_of_le_one_right (Nat.cast_nonneg _) (G₁.small i.property.1)).trans c.wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
