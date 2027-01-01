module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Paid

/-! Preserve both the clean mean of each mark and each tilted
product through one restart with the original sensor kernel. -/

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

def enlarge (b : U → B) (a : T₀ → X₀ → ℝ) : T₁ → X₁ → ℝ :=
  Function.extend up (fun i => a i ∘ shrink L k b) (fun _ _ => 0)

omit [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] [Nonempty B] in
theorem enlarge_apply (a : T₀ → X₀ → ℝ) (u : T₀) :
    enlarge b a (up u) = a u ∘ shrink L k b :=
  up.injective.extend_apply _ _ _

variable {a : Query L n (Layout.radius m ℓ (k+1)) 0 v R o → Draw L.region (L.State B U) → ℝ} {I : Finset (Query L n (Layout.radius m ℓ (k+1)) 0 v R o)}
    (h : Joining.Experiment.Projects (rw₁.restart t p.atLayer k hξ) (rw₀.volume t p hξ) ((L.embedding k).project b))

set_option maxHeartbeats 800000 in
include h in
theorem clean (_hb : Bounded (a u)) :
    (∫ x, enlarge b a (up u) x ∂(trial₁).base.law) = ∫ x, a u x ∂(trial).base.law := by
  rw [enlarge_apply]
  exact projected h (coerce_measurable (L.region_eq _)) (coerce_read _) _hb

set_option maxHeartbeats 800000 in
include h in
theorem product (_hb : ∀ i, Bounded (a i)) :
    Frontier.moment (trial₁).weight.law (enlarge b a) (I.map up) =
      Frontier.moment (trial).weight.law a I := by
  have he : Frontier.reading (I.map up) (enlarge b a) =
      Frontier.reading I a ∘ shrink L k b := by
    funext x
    simp only [Frontier.reading,prod_map,enlarge_apply,Function.comp_apply]
  refine Eq.trans ?_ (paid (f := Frontier.reading I a) h (coerce_measurable (L.region_eq _)) (coerce_read _)
    (Frontier.bounded_reading fun i _ => _hb i))
  exact integral_congr_ae (.of_forall fun x => congrFun he x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
