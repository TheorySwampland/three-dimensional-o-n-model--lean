module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Enclosed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Plan

/-! Apply the marked renewal to the exact top-level embedding.
The conditions on the repeated survey, the clean cost, and the
retained reports are the same as in the unmarked experiment. -/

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

open Recovery.Letter (Word)
open Frontier (Bounded)
open NonGaussian
open Spot (probes reweight Repeat)
open Real (exp)
variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {b : U → B} {s : List (History.Stage (Word B m × U))}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {k₀ r₀ last V : ℕ} {α δ β H z C : ℝ}
    {K : Frontier.Ordered ((L.grow (k+1))).Index (((L.grow (k+1))).letter B U) (Pattern 2 ((L.grow (k+1))).region)}
    {bias : Bias (Layer.Sensor.board σ₁ b)}
    {μ ν : Weight ((L.grow (k+1))).region (((L.grow (k+1))).State B U)}
    {a : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o) → (Draw L.region (L.State B U)) → ℝ}
    [MeasurableSpace.CountableOrCountablyGenerated ((Draw (Layout.region (L.grow (k+1))) (Layout.State (L.grow (k+1)) B U))) ((Draw (Layout.region (L.grow (k+1))) (Layout.State (L.grow (k+1)) B U)))]
local notation "R₁" => (8*R:ℕ)
local notation "T" => Query (L₁) s.length ℓ (k+1) v (R₁) o
local notation "S" => Query L s.length (w) 0 v R o
variable {mask₂ : Issue ((L.grow (k+1))) s.length → Prop}
  (G : Scene ((L.grow (k+1))) ℓ (k+1) v (((8*R:ℕ))) o σ₁)
  (c : Choice (((8*R:ℕ))) (ranks s.length (((8*R:ℕ)))) k₀ α δ β)
local notation "M" => G.mesh mask₂
local notation "F" => folder c G.positive G.raised mask₂
local notation "D" => course (F) 1 last
local notation "DL" => Zoom.onPath (M) (Lattice.plan (F) 1 last v) (Lattice.span (R₁) (ranks s.length (R₁)) k₀)
local notation "Q" => G.dossier d mask₂
local notation "J" => Set.range (up : S ↪ T)
local notation "W" => reweight (D) μ ν
local notation "P" => probes σ₁ b s (Q) (W)

variable [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]

set_option maxHeartbeats 1500000 in
theorem joint (e : Renewal (F))
    (hr₀ : r₀ ≤ R₁)
    (h : Spot.Priced (Q) (D) bias ξ K μ ν)
    (hc : History.Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (Layer.Sensor.board σ₁ b).Feeds K)
    (hr : ∀ i, (F).level i ≤ last → Repeat (Q) σ₁ b ((M).middle (e.use i) i) (D)
      ((M).limit i) (11*(M).width i/30) i (W))
    (hp : ∀ i, ∀ hi : (F).level i ≤ last, i ∈ (J) →
      (hr i hi).position.spin = loc m ℓ (k+1) ∧
      ∀ j, (L₁).level j = k+1 → (hr i hi).position.cell j = point (L₁) ℓ (k+1) j)
    (hcost : ∀ i, (F).level i ≤ last → i ∉ (J) →
      (∫ x, (P i).first x ∂(W i).law) ≤ exp (-(β*(R₁))))
    (h₀ : Frontier.Reserve (DL) μ.law ν.law (gain (R₁) δ) C V)
    (hs : Frontier.Sparse (Raw.survey (P) (theta (R₁)) (e.alarm c 1 last))
      (DL) μ.law ν.law (exp (-(β*(R₁)))) (gain (R₁) δ))
    (hm : Frontier.Sample ξ (LayerBridge.Exterior.read (L₁).region) K ν.law)
    (ht : Frontier.Price ξ r₀ H z) (hz : 4*(((R₁):ℝ)^δ/2) ≤ z)
    (he : exp (-(β*(R₁))) ≤ exp (-H))
    (hj : ∀ i, (∫ x, (P i).hit (theta (R₁)) x ∂ν.law) ≤ exp (-(β*(R₁))))
    {f : S → X₀ → ℝ} (hl : ∀ i, Nearby i (f i ∘ shrink L k b))
    (hb : ∀ i, Bounded (f i ∘ shrink L k b))
    (ha : ∀ i, (∫ x, f i (shrink L k b x) ∂ν.law) ≤ exp (-(β*(R₁))))
    {I : Finset (S)} (hI : Frontier.Batch (DL) 0 (I.map up)) :
    Frontier.moment μ.law (enlarge b f) (I.map up) ≤ gain (R₁) δ ^ I.card := by
  let g' := G.room d (G.order_at c mask₂ 1 last) hr₀
  have hu (i : T) : 1 ≤ (F).level i := by
    change 1 ≤ epoch (k+1) (source i.val)
    unfold epoch
    have hi := i.property.1
    omega
  have h₁ : Mark.Supports (Q) (J) (enlarge b f) := by
    rintro _ ⟨i,rfl⟩
    rw [enlarge_apply]
    exact (hl i).support G d mask₂
  have h₂ : ∀ i ∈ (J), Bounded (enlarge b f i) := by
    rintro _ ⟨i,rfl⟩
    rw [enlarge_apply]
    exact hb i
  have h₃ : ∀ i ∈ (J), (∫ x, enlarge b f i x ∂ν.law) ≤ exp (-(β*(R₁))) := by
    rintro _ ⟨i,rfl⟩
    rw [enlarge_apply]
    exact ha i
  refine (Mark.localized c e g' h hc hξ hk G.fits hr ?_ ?_ hu h₁ h₂ h₃ hcost
    (G.positive_level c mask₂) (G.plan_height c mask₂) h₀
    (Mark.base g' G.fits hk hξ hm ht hz he (fun i _ => hj i) h₁ h₂ h₃)
    hs hI (fun _ hi => ?_)).trans_eq (by rw [card_map])
  · rintro _ hi ⟨i,rfl⟩
    obtain ⟨hx,hy⟩ := hp (up i) hi ⟨i,rfl⟩
    rw [enlarge_apply]
    exact (hl i).enclosed _ hx hy
  · rintro _ ⟨i,rfl⟩
    change epoch (k+1) (source (up i).val) = 1
    change k+1+1-(k+1) = 1
    omega
  obtain ⟨i,_,rfl⟩ := mem_map.mp hi
  exact ⟨i,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
