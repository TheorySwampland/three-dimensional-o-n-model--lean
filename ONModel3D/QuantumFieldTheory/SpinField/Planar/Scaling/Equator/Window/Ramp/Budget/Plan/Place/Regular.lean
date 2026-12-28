module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Uniform

/-! A uniform estimate on single visits pays both absolute plan
budgets. The full lattice uses no initial Gaussian panel. For a finite
trial the initial information charge retains the exterior mask. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter Finset StatisticalMechanics MeasureTheory Scale Grid Shell
open NonGaussian (betaChi boxSum)
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open NonGaussian.Threshold (boxSum_pos)
open Trial.Relay (FreeExterior)
open Critical (slidingConstant)
open Shell.Fisher (factor)

variable {ν : State} {α C E C' γ D : ℝ} {J : ℕ} {d : Rate}
    (h : Growth ν α C) (a : Reserve α J) (b : Bridge.Calibration ν E C' γ)

include h b

theorem raw_of_regular (hh : 0 < step J) (hs : step J ≤ margin α / 16384)
    (hκ : 4*d.α ≤ tolerance α) (hr : Plan.Regular ν α C J 4) :
    a.raw h.free C d := by
  let B := max 1 (500*4*factor E C' γ*C)
  apply a.raw_of_withheld h b hh hs hκ (show 1 ≤ B from le_max_left _ _) (le_max_right _ _)
  filter_upwards [hr] with N he
  intro R i c J₀ t g W V hm hw hR hcost hB p Z hz hprice s _ hy q
  let Y₀ : Panel := ⟨∅,fun _ => 0⟩
  have h₀ : Y₀.Fits V Z := ⟨empty_subset _,fun _ hx => (notMem_empty _ hx).elim⟩
  have hμ : InRegion betaChi V ν := inRegion_of_gibbs (free_isGibbs h.free) _
  have hp : Disjoint g.P W := g.middle_inner.mono_right Geometry.region_middle
  obtain ⟨hproj,hstab⟩ := he t g hm.growth hm.constant hm.steps p hw hμ
    (FreeExterior.full h.free _) (Subset.refl _) hp (boxSum_pos h.free R) hz hprice h₀ hy q
  exact q.full hμ hw (Subset.refl _) hp g.left_free hy.1 hproj hstab hB hcost

theorem finite_of_regular (hc : FiniteCover D 3) (hd : 0 ≤ D)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*d.α ≤ tolerance α)
    (hp : 1/(d.p:ℝ) ≤ epsilon α) (l : ℕ) (hr : Plan.Regular ν α C J (16*slidingConstant)) :
    a.finite ν C d l := by
  let B := max 1 (500*(16*slidingConstant)*factor E C' γ*C)
  apply a.finite_of_withheld h b hc hd hh hs hκ hp (show 1 ≤ B from le_max_left _ _) (le_max_right _ _) l
  filter_upwards [hr] with N he
  intro n r i M δ m g t G k u W hb _ _ hm hw _ hR hcost hB p Z hz hprice h₀ s _ hy q
  have hv : W ⊆ g.W :=
    Geometry.region_middle.trans (G.middle_band.trans ((Bridge.band_cover G).trans g.core))
  have hu : g.J ∪ W ∪ G.P ⊆ g.W := union_subset (union_subset g.jin hv) (g.gap_inside G)
  have ht : Disjoint G.P W := G.middle_inner.mono_right Geometry.region_middle
  obtain ⟨hproj,hstab⟩ := he t G hm.growth hm.constant hm.steps p hw (g.in_region hb)
    (FreeExterior.finite g.contains g.σ) hu ht (boxSum_pos h.free r) hz hprice h₀ hy q
  exact q.finite (g.in_region hb) hw hu ht hy.1 (Plan.limited hz h₀ hy hv).2 hproj hstab hB hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
