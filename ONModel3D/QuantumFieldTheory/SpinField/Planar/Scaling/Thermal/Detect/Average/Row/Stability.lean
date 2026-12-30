module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Perturb
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Count

/-! Control the posterior change at a visit with both original white
tables, omitting only the prescribed strips next to the two walls,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row

variable {β : ℝ}

open Finset Scale StatisticalMechanics

variable {ν μ : State} {R : ℕ} {N X Z E F γ K U P₀ : ℝ} {t : Grid β ν R N}
    {o : Site} {S J V P : Finset Site} {Y₀ Y : Panel} {g : Gap o R S}

theorem stability (a : Bridge.Calibration β ν E F γ)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1) (hK : 0 < K) (hk : ∀ d, 1 ≤ d → d ≤ R → SquareAt ν K d)
    (p : t.Prepared U P₀) (q : t.Visit (t.U g J)) (hμ : LayerBridge.Surface.InRegion β V μ)
    (hw : 1/g.width ≤ N^t.β) (hv : J ∪ t.W g J ∪ P ⊆ V)
    (hx : 0 < X) (hl : Bridge.Limited (Bridge.tags Y₀ ∪ Bridge.tags Y) Z)
    (hp : Z/X ≤ U * whitePrice ν t.α R t.r)
    (hth : Trial.Substitute.Threshold t.α (step t.J) (cost E t.C K) N) :
    q.Stability μ X V (Trial.Substitute.remain Y₀ Y q.cut) := by
  let _ : Coupling β := ⟨a.free.pos,a.free.le⟩
  let D := inside q (Trial.Substitute.remain Y₀ Y q.cut)
  let c := Trial.Magnetic.Joint.Copy.make X D (insert q.trial q.interior) 1
  have hc : Disjoint (insert q.trial q.interior) c.labels :=
    Trial.Magnetic.Joint.Copy.disjoint ..
  have hs : ∀ d, Trial.Magnetic.Joint.Copy.b c d ≠ q.trial := fun d he =>
    disjoint_left.mp hc (mem_insert_self ..) (he ▸ Trial.Magnetic.Joint.Copy.b_mem c d)
  have he := estimates a hK hk p q hp (table q hx (retained q hl) c) hs
  have hj : J ∪ q.L ∪ q.Z ⊆ V := by
    refine Subset.trans ?_ (subset_union_left.trans hv)
    exact union_subset (union_subset subset_union_left ((q.inside_L hw).trans
      subset_union_right)) ((q.inside_Z hw).trans subset_union_right)
  exact ⟨_,Trial.Substitute.row hth he a.free hμ hj (q.clear_Z hw) (q.domain hw hv)
    (q.enclosed J) q.bounded (pinned q c a hmass) (parent q c a hmass) hc (fresh q)
    (fun j _ => selected_nonneg a _ _ _ j) (count q p (Geometry.core_cover g J t.w))
    (separated q _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Filter Equator.Window.Ramp.Budget.Plan.Scale

/-- The scale threshold holds uniformly over the thermal rows and all visits. -/
theorem regular_of_current {α C E F γ : ℝ} {J : ℕ}
    (ht : Current.BoundedTwist) (ha : 0 < α) (hc : 1 ≤ C)
    (b : Bridge.Calibrated E F γ) (hh : 0 < step J) (U : ℝ) :
    Regular α C J U := by
  obtain ⟨K,hK,hc'⟩ := Trial.Relay.Collar.eventually_ready ht
  obtain ⟨D,hD,hd⟩ := Row.square ha hc
  apply regular_of_collar ha hh hK (hc' α (step J) C ha hh)
  filter_upwards [Equator.Window.Ramp.Budget.Trial.Substitute.eventually_threshold ha hh
    (Equator.Window.Ramp.Budget.Plan.Row.cost E C D)] with N h
  intro β ν R c S J₀ V P μ B X Z Y₀ Y t g hmass hα hC hJ p hw hμ hv _ hx hz hl _ q
  have hg := t.resolution.growth
  rw [hα,hC,Scale.outer_radius t.resolution.inner t.ratio] at hg
  refine Row.stability (b β ν hg.free) hmass hD (hd β ν R hg) p q hμ hw hv hx hl hz ?_
  rw [hα,hC,hJ]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
end
