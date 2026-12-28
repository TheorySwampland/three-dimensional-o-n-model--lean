module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The two walls between successive inspections contain all earlier
queries on the inside and leave the next query on the outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Stress.Fixed.Gap
open Critical.Cut (box_subset)
open Mixing (Between)

variable {B K n R G : ℕ} {p : Wall.Pair} {e : Bool} {M d : ℝ}

theorem balanced (h : Mixing.error p ≤ 1/8) : Balanced p B K n R G e :=
  fun side j _ => (rings R G B K n e side).exchange_of_error h j

theorem balanced_averaged (p : Wall.Pair) :
    Balanced (Mixing.averaged p) B K n R G e :=
  fun side j _ => (rings R G B K n e side).exchange_averaged p j

namespace Inspection

def Spaced (r : Inspection) (G : ℕ) : Prop :=
  ∀ j k, j < k → G * r.L j ≤ r.t k

def Supported (r : Inspection) (p : Wall.Pair) : Prop :=
  ∀ j < 24, Trim.Support p (r.t j) (r.L j)

variable {r : Inspection} {j : ℕ}

theorem between (h : r.Supported p) (hs : r.Spaced G) (hG : 2 ≤ G) (hj : j < 23) :
    Between p (box (r.L j)) (box (r.t (j+1))) := by
  have h₁ := h j (by omega)
  have h₂ := h (j+1) (by omega)
  have hgap := hs j (j+1) (by omega)
  have ht := h₁.positive
  have hL := h₁.wide
  have ht' := h₂.positive
  have hL' := h₂.wide
  refine ⟨h₁.near.mono (Finset.coe_subset.mpr (box_subset (by omega))),h₂.remote.mono ?_,?_⟩
  · exact Set.Subset.trans (Delete.Source.outside (by omega))
      (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (box_subset (by omega))))
  · have := (Nat.mul_le_mul_right (r.L j) hG).trans hgap
    exact (Critical.Activation.neighborhood_box _).trans (box_subset (by omega))

theorem earlier (h : r.Supported p) (hs : r.Spaced G) (hG : 2 ≤ G) (hj : j < 23) :
    ∀ k < j+1, Arm.window (r.t k) (r.L k) ⊆ box (r.L j) := by
  intro k hk
  refine Finset.sdiff_subset.trans (box_subset ?_)
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hkj | rfl
  · have := (Nat.mul_le_mul_right (r.L k) hG).trans (hs k j hkj)
    have := (h j (by omega)).wide
    omega
  · exact le_rfl

theorem later (r : Inspection) (j : ℕ) :
    Disjoint (Arm.window (r.t j) (r.L j)) (box (r.t j)) := by
  refine Finset.disjoint_left.mpr fun x hx hx' => ?_
  exact (Finset.mem_sdiff.mp hx).2 (box_subset (by omega) hx')

def Bound (r : Inspection) (p : Wall.Pair) (j : ℕ) : Prop :=
  ∀ hp : Between p (box (r.L j)) (box (r.t (j+1))), Mixing.Bound hp.pair (1/1024)

end Inspection

theorem spaced (hR : 1 ≤ R) (hG : 1 ≤ G) (e side : Bool) :
    (rings R G B K n e side).Spaced G :=
  gap hR hG _

theorem Prepared.supported (h : Prepared p B K n R G e M d) (side : Bool) :
    (rings R G B K n e side).Supported p :=
  fun j hj => (h side j hj).1

theorem mixed (hR : 1 ≤ R) (hG : 2 ≤ G) (h : Prepared p B K n R G e M d)
    (hl : 1 - 1/2048 ≤ (source p).real Set.univ) (hu : (source p).real Set.univ ≤ 2)
    (hb : ∀ side, ∀ j < 23, (rings R G B K n e side).Bound p j) :
    Mixed p B K n R G e := by
  intro side j hj i
  let r := rings R G B K n e side
  cases j with
  | zero => exact r.mix_zero i (by norm_num) (by linarith only [hl]) hu
  | succ j =>
    have hs : r.Spaced G := spaced hR (by omega) e side
    have ht : r.Supported p := h.supported side
    have hp := Inspection.between ht hs hG (by omega : j < 23)
    exact r.mix _ i hp (Inspection.earlier ht hs hG (by omega)) (r.later _) (hb _ _ (by omega) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
