module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Screening

/-! The modified roots use the same sparse report estimate.
In the clean law they are local observations of the original
raw spin volume. -/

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

open LayerBridge.Exterior (read)
variable {ε γ H z : ℝ}

omit [Nonempty B] [Nonempty U] [Fintype T]
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))] in
theorem sparse (hs : Sparse (Raw.survey (probes σ b s q w) θ C) D μ.law ν.law ε γ) :
    Sparse (plan (probes σ b s q w) θ C J a err) D μ.law ν.law ε γ := by
  intro _ _ h f hf
  exact hs h f fun i hi =>
    ⟨(hf i hi).upper,(hf i hi).record,(hf i hi).bounded,(hf i hi).small⟩

omit [Fintype T] in
theorem base (g : Room q M u D) (h : ∀ i, (q i).Fits σ)
    (hk : (board σ b).Feeds K) (hξ : IsFreeBoundaryState betaChi ξ)
    (hm : Frontier.Sample ξ (LayerBridge.Exterior.read L.region) K ν.law)
    (hp : Frontier.Price ξ r₀ H z) (hz : 4*γ ≤ z) (he : ε ≤ exp (-H))
    (hj : ∀ i, D.pivot ≤ D.level i →
      (∫ x, (probes σ b s q w i).hit θ x ∂ν.law) ≤ ε)
    (hl : Supports q J a) (hb : ∀ j ∈ J, Bounded (a j))
    (ha : ∀ j ∈ J, (∫ x, a j x ∂ν.law) ≤ ε) :
    Frontier.Deep (plan (probes σ b s q w) θ C J a err) D μ.law
      (ν.law) ε (exp (-γ)) := by
  let V := probes σ b s q w
  have ht := Layer.fits (u := g.region) hk
    (S := fun i => (q i).raw) (H := fun i => (q i).known σ b s)
    (fun i => (q i).subtree σ b (h i))
    (fun i _ hj => u.inner (g.raw i _ (subset_neighborhood _ hj)))
  have hs (i) : g.region.Sees i (Layer.total (L.letter B U) (q i).raw (q i).tree) :=
    ⟨fun _ hj => u.inner (g.raw i _ (subset_neighborhood _ hj)),fun _ _ he => he⟩
  refine ht.deep hξ hm hp hz he (fun i hi => ?_) ?_
  · refine ⟨hit hb i,?_⟩
    by_cases hi' : i ∈ J
    · simp only [plan,ite_eq_left hi']
      exact ⟨(hs i).reading (hl _ hi'),(ha _ hi').trans he⟩
    simp only [plan,ite_eq_right hi']
    have hr : g.region.Sees i (V i).wall :=
      seen ((q i).wall σ b (w i) (h i)) (fun _ hj => u.inner (g.raw i _ hj))
    exact ⟨hr.reading (fun _ _ => (V i).hit_eq θ),(hj i hi).trans he⟩
  intro i _ _ f hf
  have hr : g.region.Sees i (V i).fixed :=
    seen ((q i).fixed σ b (w i) (h i))
      (fun _ hj => u.inner (g.raw i _ (subset_neighborhood _ hj)))
  exact hr.reading hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
