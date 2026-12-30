module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Launch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Resume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Wide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Two local estimates suffice for every visit, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

namespace Visit
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit

open Finset StatisticalMechanics MeasureTheory Scale Budget.Geometry

open Stress.Fixed.Construction.Displacement.Report
open scoped Real

variable {ν μ : State} {R : ℕ} {N X B : ℝ} {t : Grid β ν R N}
    {c : Site} {S V J P : Finset Site} {Y₀ Y : Panel}
    {g : Gap c R S} (q : t.Visit (t.U g J))

def Projection (μ : State) : Prop :=
  ∃ (ρ : State) (K : ℝ), 1 ≤ K ∧
    Trial.Relay.TrialThreshold t.α t.C (4*t.C*K) N (step t.J) ∧
    Trial.Relay.Prepared β ν ρ μ q.o q.T (J ∪ q.L ∪ q.Z)
      t.α K N (step t.J) (t.height q.i) t.r (1/N^49)

def Stability (μ : State) (X : ℝ) (V : Finset Site) (D : Finset White.Tag) : Prop :=
  ∃ E, Trial.Substitute.Perturbation β μ X V (J ∪ q.L) q.Z q.Q D q.A q.trial
    (N^(-(margin t.α/4096))) (1/N^49) E

include t in
private theorem total_error : 1/N^49 + 1/N^49 ≤ 1/N^48 := by
  have h₂ := (show (2:ℝ) ≤ 8 by norm_num).trans (t.large.trans
    (Real.rpow_le_self_of_one_le t.size.one (by linarith only [t.size.small])))
  have hn := t.size.base
  rw [← add_div,pow_succ]
  field_simp
  linarith only [h₂]

theorem finite (hμ : LayerBridge.Surface.InRegion β V μ) (hw : 1/g.width ≤ N^t.β)
    (hv : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy : Y.support ⊆ t.W g J)
    (hd : ∀ j ∈ Bridge.tags Y₀ ∪ Bridge.tags Y, j.1 ∈ V)
    (hproj : q.Projection μ)
    (hstab : q.Stability μ X V (Trial.Substitute.remain Y₀ Y q.cut)) (hB : 1 ≤ B)
    (hcost : ∀ e : Set White.Sample,
      (∫ p in e, max (Centered.increment β μ X V J P (t.W g J) (mask Y₀ (t.W g J)) p) 0
        ∂White.law μ X) ≤ N^10 * √((White.law μ X).real e)) :
    q.Withheld (t.W g J) μ X V J P Y₀ Y B := by
  obtain ⟨ρ,K,hk,u,a⟩ := hproj
  obtain ⟨E,d⟩ := hstab
  have he := total_error (t := t)
  have hn := t.size.base
  have h := (q.background hμ hw hv hp hy hd).level
    (q.outerScreen hw hv hp) (q.innerScreen hw hv hp)
    (t.resolution.level t.stop q.active) q.short u hk a
    (t.inner_cube q.o q.i) (t.inset_cover q.active q.selected) rfl
    (q.domain hw hv) (q.enclosed J) d
    (q.clear_Q hw hv hp) q.bounded q.displayed
    (q.reads_old hw hv hp) q.absent (by positivity : 0 ≤ N^10)
    hcost (t.bad_probability he)
  exact q.withheld hw hv hp (h.weaken (t.bad_price le_rfl le_rfl he hB))

end Visit

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan

section

variable {β : ℝ}

open Filter Finset StatisticalMechanics MeasureTheory Scale

def Regular (α C : ℝ) (J : ℕ) (U : ℝ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) {R : ℕ} {c : Site} {S J₀ V P : Finset Site}
    {μ : State} {B X Z : ℝ} {Y₀ Y : Panel} (t : Grid β ν R N) (g : Gap c R S),
    (R:ℝ) * Thermal.m β ≤ 1 → t.α = α → t.C = C → t.J = J → t.Prepared U B →
    1/g.width ≤ N^t.β → LayerBridge.Surface.InRegion β V μ → Trial.Relay.FreeExterior β μ V →
    J₀ ∪ t.W g J₀ ∪ P ⊆ V → Disjoint P (t.W g J₀) →
    0 < X → 0 ≤ Z → 2*Z/X ≤ U * whitePrice ν t.α R t.r →
    Y₀.Fits V Z → Y.Fits (t.W g J₀) Z →
    ∀ q : t.Visit (t.U g J₀),
      q.Projection μ ∧ q.Stability μ X V (Trial.Substitute.remain Y₀ Y q.cut)

end

section

variable {β : ℝ}

open Filter Finset StatisticalMechanics MeasureTheory Scale

variable {ν μ : State} {R j : ℕ} {N α C U K : ℝ} {t : Grid β ν R N}
    {c : Site} {S V J P : Finset Site} {g : Gap c R S}

theorem Grid.Visit.project (q : t.Visit (t.U g J))
    (hk : 1 ≤ K)
    (hu : Trial.Relay.TrialThreshold t.α t.C (4*t.C*K) N (step t.J))
    (h : Trial.Relay.Collar.Ready β ν t.α t.C K (step t.J) N)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hw : 1/g.width ≤ N^t.β)
    (hμ : LayerBridge.Surface.InRegion β V μ) (he : Trial.Relay.FreeExterior β μ V)
    (hv : J ∪ t.W g J ∪ P ⊆ V) :
    q.Projection μ := by
  have hi := subset_union_right.trans (subset_union_left.trans hv)
  exact ⟨_,K,hk,hu,h (t.resolution.level t.stop q.active)
    (by rwa [Scale.outer_radius t.resolution.inner t.ratio])
    (he.mono ((q.reference_inside hw).trans hi))
    q.reference_neighbors (q.enclosed J) (hμ q.T ((q.inside_T hw).trans hi))⟩

theorem regular_of_collar (ha : 0 < α) (hh : 0 < step j)
    (hk : 1 ≤ K)
    (hc : ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State),
      Trial.Relay.Collar.Ready β ν α C K (step j) N)
    (hs : ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) {R : ℕ} {c : Site} {S J V P : Finset Site}
      {μ : State} {B X Z : ℝ} {Y₀ Y : Panel} (t : Grid β ν R N) (g : Gap c R S),
      (R:ℝ) * Thermal.m β ≤ 1 → t.α = α → t.C = C → t.J = j → t.Prepared U B →
      1/g.width ≤ N^t.β → LayerBridge.Surface.InRegion β V μ →
      J ∪ t.W g J ∪ P ⊆ V → Disjoint P (t.W g J) →
      0 < X → 2*Z/X ≤ U * whitePrice ν t.α R t.r →
      Bridge.Limited (Bridge.tags Y₀ ∪ Bridge.tags Y) (2*Z) →
      (∀ d ∈ Bridge.tags Y₀ ∪ Bridge.tags Y, d.1 ∈ V) →
      ∀ q : t.Visit (t.U g J), q.Stability μ X V (Trial.Substitute.remain Y₀ Y q.cut)) :
    Regular α C j U := by
  filter_upwards [Trial.Relay.eventually_trial ha hh C (4*C*K),hc,hs] with N hu hv hs
  intro β ν R c S J V P μ B X Z Y₀ Y t g hmass ha hc hj p hw hμ he hV hp hx hz hl h₀ hy q
  obtain ⟨hL,hD⟩ := limited hz h₀ hy (subset_union_right.trans (subset_union_left.trans hV))
  refine ⟨q.project hk ?_ ?_ hmass hw hμ he hV,
    hs β ν t g hmass ha hc hj p hw hμ hV hp hx hl hL hD q⟩
  · rw [ha,hc,hj]
    exact hu
  rw [ha,hc,hj]
  exact hv β ν

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
end
