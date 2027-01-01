module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.LocalOpening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Pay

/-! Preserve the diameter and length constraints each time a marked
query is replaced by the alarm of its inner sweep. -/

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
    {I : Finset T} {j : ℕ}

set_option maxHeartbeats 1100000 in
theorem localized {v : ℕ} (c₀ : Choice R k m₀ α δ β) (e : Renewal F)
    (g : Room q M u (course F pivot last))
    (h : Priced q (course F pivot last) d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)
    (hr : ∀ i, F.level i ≤ last → Repeat q σ b (M.middle (e.use i) i) (course F pivot last)
      (M.limit i) (11*M.width i/30) i (reweight (course F pivot last) μ ν))
    (hf : ∀ i, ∀ hi : F.level i ≤ last, i ∈ J → Enclosed (hr i hi) (a i))
    (hJ : ∀ i ∈ J, F.level i = pivot) (hu : ∀ i, pivot ≤ F.level i)
    (hl : Supports q J a) (hb : ∀ i ∈ J, Bounded (a i))
    (ha : ∀ i ∈ J, (∫ x, a i x ∂ν.law) ≤ exp (-(β*R)))
    (hp : ∀ i, F.level i ≤ last → i ∉ J →
      (∫ x, (probes σ b s q (reweight (course F pivot last) μ ν) i).first x
        ∂(reweight (course F pivot last) μ ν i).law) ≤ exp (-(β*R)))
    (hs₀ : ∀ i, 0 < F.level i) (hw : ∀ i, 2*M.width i ≤ F.height (F.level i))
    (h₀ : Frontier.Reserve (Zoom.onPath M (Lattice.plan F pivot last v) (Lattice.span R k m₀)) μ.law ν.law (gain R δ) A₀ N)
    (hd : Frontier.Deep (plan (probes σ b s q (reweight (course F pivot last) μ ν)) (theta R)
      (e.alarm c₀ pivot last) J a (amount M α)) (course F pivot last) μ.law ν.law
      (exp (-(β*R))) (gain R δ))
    (hs : Sparse (Raw.survey (probes σ b s q (reweight (course F pivot last) μ ν)) (theta R)
      (e.alarm c₀ pivot last)) (Zoom.onPath M (Lattice.plan F pivot last v) (Lattice.span R k m₀)) μ.law ν.law (exp (-(β*R))) (gain R δ))
    (hI : Batch (Zoom.onPath M (Lattice.plan F pivot last v) (Lattice.span R k m₀)) j I) (hi : ∀ i ∈ I, i ∈ J) :
    Frontier.moment μ.law a I ≤ gain R δ ^ I.card := by
  let V := probes σ b s q (reweight (course F pivot last) μ ν)
  let X := plan V (theta R) (e.alarm c₀ pivot last) J a (amount M α)
  have he : Frontier.reading I a = Frontier.reading I X.hit := by
    funext x
    exact prod_congr rfl fun i h => congrFun (show a i = X.hit i from
      (ite_eq_left (hi i h)).symm) x
  unfold Frontier.moment
  rw [he]
  have hd' : Frontier.Deep X (Zoom.onPath M (Lattice.plan F pivot last v) (Lattice.span R k m₀)) μ.law ν.law
      (exp (-(β*R))) (gain R δ) := by
    intro S hS hg f hf
    exact hd S hS hg f fun i hi => (hf i hi).imp_right fun h =>
      ⟨h.upper,h.record,h.bounded,h.small⟩
  refine sparse_hits (B := 8/theta R) h₀ hd' (hit hb) (sparse hs) ?_ hI
  intro i hi'
  refine Zoom.trail_step (L := Lattice.plan F pivot last v) (hs₀ i)
    (fun _ hh _ ht => (e.within c₀ pivot last hh ht).2) ?_
  refine Lattice.local_step (L := course F pivot last) (zero_lt_one.trans_le c₀.big).le
    (hs₀ i) (hw i) (fun _ hh _ ht => (e.within c₀ pivot last hh ht).2) ?_
  refine renew c₀ e g h hc hξ hk hq hi' (hr i hi') (hf i hi')
    (fun j hj => (hJ j hj).trans_le (hu i)) hl hb ?_ (hp _ hi')
  intro hj
  rw [show reweight (course F pivot last) μ ν i = ν from ite_eq_right (not_lt.mpr (hu i))]
  exact ha i hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
