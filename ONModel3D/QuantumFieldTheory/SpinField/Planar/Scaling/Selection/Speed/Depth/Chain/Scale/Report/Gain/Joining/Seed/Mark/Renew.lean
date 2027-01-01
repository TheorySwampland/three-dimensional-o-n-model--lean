module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Price
import Mathlib.Tactic.Linarith

/-! A single generation of marked roots can be attached to a
renewal at any level which never appears as a child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory

open Shield.Layer
open Layer.Sensor (board)
open Joining.History (Stage Disclosure)
open Layer.Spot (probes reweight Priced Repeat Enclosed Local)
open Raw (Draw Probe Weight)
open NonGaussian
open Raw.Exchange (beyond)
open Recovery.Letter (Word)
open scoped ENNReal

variable {B U : Type} {m : ℕ} {L : Experiment.Layout m} {b : U → B}
    {σ : Layer.Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T} {q : T → Spot L s.length}
    [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {w : T → Weight L.region (L.State B U)}
    {D : Frontier.Layout T}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]
    {J : Set T} {a : T → Draw L.region (L.State B U) → ℝ}
    {C : T → Finset (Finset T)} {θ : ℝ} {err : T → ℝ}

open Shield.Lattice (Mesh Space Archive Folder Choice Renewal course ratio theta gain)
open Real (exp)
variable {A : Type} [Fintype T] [Fintype A] [DecidableEq A]
    {r₀ k R m₀ pivot last N : ℕ} {c p α δ β A₀ : ℝ}
    {M : Mesh T R k} {u : ScaleMap M c r₀} {Y : Archive A}
    {F : Folder M Y p (ratio k (R^2) m₀)}

variable [IsProbabilityMeasure μ.law] [IsProbabilityMeasure ν.law]

set_option maxHeartbeats 1000000 in
theorem renew (c₀ : Choice R k m₀ α δ β) (e : Renewal F)
    (g : Room q M u (course F pivot last))
    (h : Priced q (course F pivot last) d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)
    (hu : F.level t ≤ last)
    (hr : Repeat q σ b (M.middle (e.use t) t) (course F pivot last)
      (M.limit t) (11*M.width t/30) t (reweight (course F pivot last) μ ν))
    (hf : t ∈ J → Enclosed hr (a t))
    (hJ : ∀ i ∈ J, F.level i ≤ F.level t) (hl : Supports q J a)
    (hb : ∀ j ∈ J, Bounded (a j))
    (ha : t ∈ J → (∫ x, a t x ∂(reweight (course F pivot last) μ ν t).law) ≤ exp (-(β*R)))
    (hp : t ∉ J → (∫ x, (probes σ b s q (reweight (course F pivot last) μ ν) t).first x
      ∂(reweight (course F pivot last) μ ν t).law) ≤ exp (-(β*R))) :
    let D := course F pivot last
    let V := probes σ b s q (reweight D μ ν)
    let X := plan V (theta R) (e.alarm c₀ pivot last) J a (amount M α)
    Frontier.Step X D μ.law ν.law (exp (-(β*R))) (gain R δ) (8/theta R) t := by
  let V := probes σ b s q (reweight (course F pivot last) μ ν)
  let C := e.alarm c₀ pivot last
  let P := Raw.census (c₀.budget M) (e.band c₀ pivot last t).choose_spec (M.limit_pos t).le
    (Children (course F pivot last) t)
  have hb' := c₀.inner _ (M.limit_pos t)
  have h₀ : 0 ≤ amount M α t :=
    (Sweep.cost_nonneg hb'.rate.positive.le P.family).trans P.bound
  have h₁ : amount M α t ≤ 1 :=
    hb'.near.trans (by linarith only [cost_unit c₀])
  have he : ∀ S ∈ C t, ∀ j ∈ S, j ∉ J := fun _ hS j hj he =>
    ((e.within c₀ pivot last hS hj).1.not_ge (hJ j he))
  obtain ⟨h₂,h₃⟩ := panel (θ := theta R) (err := amount M α) (D := course F pivot last)
    (w := reweight (course F pivot last) μ ν)
    hξ hk hq (h.initial t) (fun _ hj => g.apart hj) (fun S hS j hj => by
      obtain ⟨h₁,h₂⟩ := e.within c₀ pivot last hS hj
      exact g.within h₁ h₂) he hl hb h₀ h₁
  exact step hb he hu (Spot.reference t) hb'.positive (cost_unit c₀) h₀ hb'.near hb'.small
    ha hp h₂ h₃ (fun _ h => P.valid h) (P.budget hb') (price c₀ e g h hc hξ hk hq hr hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
