module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Renewal

/-! The price for the first replacement of a raw block. The two
error probabilities use exactly the lists of the ordinary renewal. -/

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
open Raw.Exchange (Correct Access Within Free beyond)
open March (Zone Spacing Next)
open Shield.Tree (Balls)

namespace Spot

variable (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)

open MeasureTheory NonGaussian
open Raw.Exchange (splice Carries)
open Frontier (Ordered)
open scoped ENNReal

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    [Nonempty B] [Nonempty U]
    {K : Ordered L.Index (L.letter B U) (Pattern 2 L.region)}
    {d : Bias (board σ b)}
    {μ ν : Weight L.region (L.State B U)}
    {ξ : ProbabilityMeasure (SpinConfiguration 2)}
    {w : T → Weight L.region (L.State B U)}
    {D : Frontier.Layout T}

open Shield.Lattice (Mesh Space Archive Folder Choice Renewal course ratio theta gain
  span outer decay coefficient)
open Real (exp)
variable {σ b q}
    {A : Type} [Fintype T] [Fintype A] [DecidableEq A]
    {r₀ k n l R m₀ pivot last N : ℕ} {c p α δ β A₀ : ℝ}
    {M : Mesh T R k} {u : ScaleMap M c r₀} {Y : Archive A}
    {F : Folder M Y p (ratio k (R^2) m₀)}
    {z : Space} {j : Site} {use : T → Prop} {Q : Ports (L.State B U)}
    [MeasurableSpace.CountableOrCountablyGenerated
      (Draw L.region (L.State B U)) (Draw L.region (L.State B U))]

open Shield.Lattice (grid spacing)
open Shield.Tree (expense)

theorem block_price {Y₀ : Type} {f : Draw L.region (L.State B U) → Y₀}
    (c₀ : Choice R k m₀ α δ β) (e : Renewal F)
    (g : Room q M u (course F pivot last))
    (h : Priced q (course F pivot last) d ξ K μ ν)
    (hc : Disclosure (b ∘ Prod.snd) s) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hq : ∀ i, (q i).Fits σ)
    (hr : Repeat q σ b (M.middle (e.use t) t) (course F pivot last)
      (M.limit t) (11*M.width t/30) t (reweight (course F pivot last) μ ν))
    (hf : Enclosed hr f) (x : Draw L.region (L.State B U)) :
    let W := reweight (course F pivot last) μ ν
    let V := probes σ b s q W
    Frontier.Cross ((W t).posterior (V t).full x) ((W t).posterior (V t).fixed x)
      f (expense grid (M.limit t) (Shield.Lattice.spacing (M.limit t) (R^2)) α (R^2))
      (e.alarm c₀ pivot last t) (Raw.hits V (theta R)) := by
  let V := probes σ b s q (reweight (course F pivot last) μ ν)
  let a := e.band c₀ pivot last t
  let c := Raw.census (c₀.budget M) a.choose_spec (M.limit_pos t).le
    (Frontier.Children (course F pivot last) t)
  have hj := fun i => (V i).bounded_hit (theta R)
  have hs := repeat_block (θ := theta R) (a := x) g h hc hξ hk hq hr (e.later t) hf
  exact c.cross (c₀.budget M).rate hj
    (hs.inner (c₀.budget M) a.choose_spec (M.limit_pos t).le
      (F.register pivot last _ (le_max_left _ _))
      (F.middle pivot last (pow_pos c₀.large _) (le_max_right _ _) (e.height t)
        (e.use t) (e.later t) (e.finer t)) hj)

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
