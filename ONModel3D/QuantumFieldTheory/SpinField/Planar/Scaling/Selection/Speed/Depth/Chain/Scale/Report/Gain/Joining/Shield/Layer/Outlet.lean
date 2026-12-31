module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sewn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Interior

/-! Supply both terminal comparisons on a dossier of physical
tasks. The inner test is the next disclosure of one mother. The
outer test retains any permitted observation of the chosen ports. -/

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

variable {σ b q}
    {E : Type} [MetricSpace E] {G : Balls T E} {Z : Zone G} {J F : Evidence (L.State B U)}
    {θ r l : ℝ} {a : Draw L.region (L.State B U)} {Y : Type} {y₀ : Draw L.region (L.State B U) → Y}
    {h : Sweep.State T}

open Sweep (State)
open March (Inside Closed Legal)
open Raw.Exchange (patch)
variable [Fintype T] {Q : Ports (L.State B U)} {I O : Finset Site}
    {M : Position (station σ b s q) Z}

structure Interior (M : Position (station σ b s q) Z) (t : T) (h : State T)
    (w : T → Weight L.region (L.State B U)) : Prop where
  away : Disjoint (M.raw h) (q t).rim
  inside : source (q t).home ∈ M.atoms h
  cover : M.Cover h (probes σ b s q w t).fixed
  keep : ∀ u v : Draw L.region (L.State B U), (probes σ b s q w t).fixed.same u v →
    (probes σ b s q w t).fixed.code u.2 (patch (M.atoms h) u.2 v.2)

omit [Nonempty B] [Nonempty U] [Fintype T] in
theorem Interior.read (g : Interior M t h w) (u v : Draw L.region (L.State B U))
    (hu : (probes σ b s q w t).fixed.same u v)
    (hx : (board σ b).Cross (M.raw h) (M.atoms h) u v) :
    (probes σ b s q w t).read.view (splice (M.raw h) (M.atoms h) u v) =
      (probes σ b s q w t).read.view v := by
  apply (Raw.Evidence.view_eq).mpr
  apply Raw.Evidence.same_join.mpr
  refine ⟨?_,(Issue.agree (hx.new g.inside)).symm⟩
  have hk := Raw.Evidence.same_join.mp hu
  constructor
  · intro i hi
    rw [Raw.Exchange.spin]
    split
    · rfl
    exact hk.1.1 i hi
  exact ((q t).known σ b s).equiv.trans
    (((q t).known σ b s).equiv.symm (g.keep _ _ hu).1) hk.1.2

theorem inner_end (g : Interior M t h w) (hξ : IsFreeBoundaryState betaChi ξ)
    (hk : (board σ b).Feeds K) (hw : Carries (w t) ξ K d.weight)
    (he : ∀ x y, d.external x = d.external y)
    (hp : Raw.Pair (panel σ b s q) (Raw.hits (probes σ b s q w) θ)
      (probes σ b s q w t).full (probes σ b s q w t).fixed a a h x y)
    (hl : Legal Z r h) (hc : Closed Z h) :
    Frontier.Compare ((w t).posterior ((panel σ b s q).stage (probes σ b s q w t).full h) x)
      ((w t).posterior ((panel σ b s q).stage (probes σ b s q w t).fixed h) y)
      (probes σ b s q w t).read.view 0 :=
  interior hξ hk hw hc hl hp ((q t).adds σ b (w t))
    (fun _ hi => (q t).inside σ b (w t) (disjoint_left.mp g.away hi))
    (fun _ _ => (q t).full_code σ b (w t)) g.keep g.cover (fun _ _ => he _ _) g.read

theorem outer_end {Y' C : Type} {f : L.State B U → Y} {u : L.State B U → C} {g : Y → Y'}
    (hξ : IsFreeBoundaryState betaChi ξ) (hk : (board σ b).Feeds K)
    (hw : Carries μ ξ K d.weight) (he : ∀ x y, d.external x = d.external y)
    (ht : Q.Test I O f u g)
    (hp : Raw.Pair (panel σ b s q) (Raw.hits (probes σ b s q w) θ)
      (.record f) (.record (g ∘ f)) a a h x y)
    (hl : Legal Z r h) (hc : Closed Z h)
    (hh : Sewn (board σ b) Q I O (M.raw h) (M.atoms h))
    (hm : M.Cover h (.record (g ∘ f))) :
    Frontier.Compare (μ.posterior ((panel σ b s q).stage (.record f) h) x)
      (μ.posterior ((panel σ b s q).stage (.record (g ∘ f)) h) y) (u ∘ Prod.snd) 0 :=
  sewn_end hξ hk hw hc (M.wall hl) (M.guard hl) hp ht hh
    (fun _ _ he => hm.cross hc ⟨fun _ e => (notMem_empty _ e).elim,he.symm⟩)
    (fun _ _ => he _ _)

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
