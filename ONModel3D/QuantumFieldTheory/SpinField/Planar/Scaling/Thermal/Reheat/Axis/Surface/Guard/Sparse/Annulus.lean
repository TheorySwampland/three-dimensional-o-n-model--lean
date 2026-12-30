module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Bounded

/-! The support of a finite relay may change with volume. Enlarge it
to the entire part of the annulus at a prescribed distance from the
record. This leaves two true-spin conditional informations, both
indexed by fixed finite sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat missing)

open NonGaussian (boxSum)
open Equator.Window
open Equator.Window.Ramp (truth reveal truth_read truth_disjoint)
open Equator.Arm.Opening.Guard (flat_covered)
open Equator.Arm.Opening.Guard.Corner (cube_le)
open Finset
open scoped Classical

def safe (o : Site) (J : Finset Site) (q : ℕ) (c : ℝ) : Finset Site :=
  (move o (box (2*q)) \ move o (box q)).filter fun x => ∀ y ∈ J, c*q ≤ ‖x - y‖

theorem relay_cost (hr : Relay) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ β : Band, (q:ℝ)*Thermal.m β ≤ 1 →
      ∀ (o : Site) (J P Q : Finset Site), Flat J → P ⊆ move o (box q) →
        Disjoint Q (move o (box (2*q))) →
        information β J P Q ≤ information β J P (safe o J q c) + ε := by
  obtain ⟨L,c,_,hc,hq⟩ := hr 2 ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [hq] with q ht β hm o J P Q hJ hP hQ
  let V := J ∪ Q ∪ move o (box (20*q))
  have hj : J ⊆ V := subset_union_left.trans subset_union_left
  have hq : Q ⊆ V := subset_union_right.trans subset_union_left
  have ho : move o (box (20*q)) ⊆ V := subset_union_right
  have hp : P ⊆ V := hP.trans ((cube_le (by omega)).trans ho)
  have hs : safe o J q c ⊆ V :=
    filter_subset _ _ |>.trans (sdiff_subset.trans ((cube_le (by omega)).trans ho))
  have hps : Disjoint P (safe o J q c) :=
    disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (mem_filter.mp hy).1).2 (hP hx)
  refine le_of_tendsto_of_tendsto (cmi_limit β J P Q)
    ((cmi_limit β J P _).add_const ε) ?_
  filter_upwards [eventually_subset_box (neighborhood V)] with n hnb
  have hv := (subset_neighborhood V).trans hnb
  obtain ⟨Y,hY,hy,hsep⟩ := ht β hm o J n (flat_covered hJ) (ho.trans hv)
  have hsafe : Y.support ⊆ safe o J q c := fun x hx => mem_filter.mpr ⟨hY.1 hx,hy x hx⟩
  have hμ : LayerBridge.Surface.InRegion (β:ℝ) V (sample β n) :=
    Detect.Window.Ramp.Budget.Density.in_region XY.aligned hnb
  have hV := (hμ V (Subset.refl _)).window
  let X := boxSum (XY.freeState β) q
  rw [← Panel.exact_cost X hnb hj hp hq,← Panel.exact_cost X hnb hj hp hs]
  refine (reveal (Detect.Window.Ramp.Shell.submodular hV X) (truth_read P Y) (truth Q) (truth J)).trans ?_
  refine add_le_add (coarse hV ?_ (truth_disjoint hps) (truth_read P Y)) ?_
  · intro i hi
    rw [Ramp.sites_read] at hi
    exact hsafe hi
  exact hsep P Q V hP hQ (Equator.Prior.Sheet.window_subset ho) hnb hj hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
