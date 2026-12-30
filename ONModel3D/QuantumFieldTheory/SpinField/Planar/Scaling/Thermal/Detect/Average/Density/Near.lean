module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Cut
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Product domination at bounded separation in lattice units, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Density

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Density

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics NonGaussian
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {V W Λ : Finset Site}
    {c : Site} {r : ℕ} {h K : ℝ}

variable (β) in
def nearCost (K : ℝ) : ℝ := 1 + 12 * |β| * (11 * |K|)^3

theorem near_bound (hr : 0 < r) (hh : 0 < h) (hw : W ⊆ move c (box (4*r)))
    (hk : h * r ≤ K) :
    12 * |β| * (neighborhood W).card ≤ nearCost β K * (1/h)^3 := by
  have h1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 : (r : ℝ) ≤ |K| * (1/h) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hh, mul_comm]
    exact hk.trans (le_abs_self K)
  have h3 : ((neighborhood W).card : ℝ) ≤ (11 * |K|)^3 * (1/h)^3 := by
    have hs := (Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors hw).trans (neighbor_ball c (4*r))
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [move, card_map, PhaseDiagram.Pressure.box_card, ← mul_pow]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc]
    linarith only [h1, h2]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 12 * |β|)).trans ?_
  rw [← mul_assoc, nearCost]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem local_near (hν : LayerBridge.Surface.InRegion β (V ∪ W) ν)
    (hr : 0 < r) (hh : 0 < h) (hw : W ⊆ move c (box (4*r)))
    (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) (hk : h * r ≤ K) :
    Nonempty (Split β ν V W (nearCost β K * (1/h)^3)) := by
  obtain ⟨s⟩ := energy hν (disjoint_of_gap hr hh hv) subset_union_right
  exact ⟨s.raise (near_bound hr hh hw hk)⟩

theorem finite_near (σ : SpinConfiguration 2)
    (hr : 0 < r) (hh : 0 < h) (hw : W ⊆ move c (box (4*r)))
    (hv : ∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) (hk : h * r ≤ K)
    (hi : neighborhood (V ∪ W) ⊆ Λ) :
    Nonempty (Split β (volumeLaw β Λ 0 σ) V W (nearCost β K * (1/h)^3)) :=
  local_near (in_region σ hi) hr hh hw hv hk

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Density
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget

section

variable {β : ℝ}

open MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- One constant serves every positive coupling up to the critical one. -/
theorem finiteCover_of_twist (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) [Coupling β], FiniteCover β C 3 := by
  obtain ⟨C,hC,hf⟩ := Density.finite_far ht
  refine ⟨max C (Density.nearCost betaChi 15),lt_max_of_lt_left hC,?_⟩
  intro β _ r hr c V W Λ σ h hh hu hw hv hi
  rcases le_total 15 (h * (r : ℝ)) with hl | hl
  · obtain ⟨s⟩ := hf β r c V W Λ σ h hh hu hl hw hv hi
    exact ⟨s.raise (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · obtain ⟨s⟩ := Density.finite_near (β := β) σ hr hh hw hv hl hi
    have hb : Density.nearCost β 15 ≤ Density.nearCost betaChi 15 := by
      unfold Density.nearCost
      rw [abs_of_pos (coupling_pos β),abs_of_pos ((coupling_pos β).trans_le (coupling_le β))]
      have := coupling_le β
      gcongr
    exact ⟨s.raise (mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) (by positivity))⟩

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Centered

section

variable {β : ℝ}

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian Buffer
open LayerBridge.Surface (InRegion)

variable {ν : Channel.State} {J P U W : Finset Site} {l b F : ℝ}

theorem event (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ) (Y : Panel) (hl : 0 < l)
    (hv : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*l ≤ dist x y)
    (ha : J ∪ P ⊆ U) (hw : W ⊆ U) (hs : Y.support ⊆ U)
    (s : Split β ν (Buffer.outside (J ∪ P) W Y.support l) (inside W Y.support l) b) (hb : 0 ≤ b)
    (hg : ∀ E : Set Sample, (∫ p in E, max (middle β ν X U (J ∪ P) W Y l p) 0 ∂White.law ν X)
      ≤ F * Real.sqrt ((White.law ν X).real E)) (E : Set Sample) :
    (∫ p in E, max (increment β ν X U J P W Y p) 0 ∂White.law ν X) ≤
      (b + 12 + F) * Real.sqrt ((White.law ν X).real E) := by
  let A := Buffer.outside (J ∪ P) W Y.support l
  let B := inside W Y.support l
  let L := part Y (far W Y.support l)
  let R := part Y (near W Y.support l)
  have hA : A ⊆ U := union_subset ha ((filter_subset _ _).trans hs)
  have hB : B ⊆ U := union_subset hw ((filter_subset _ _).trans hs)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hl.not_ge ((remain hl.le hv x hy x hx).trans_eq (dist_self x))
  have he : Bridge.tags (part Y (side W Y.support l)) = Bridge.tags L ∪ Bridge.tags R := by
    rw [side,tag_union,union_comm]
  have hm : Estimate ν X (middle β ν X U (J ∪ P) W Y l) F :=
    ⟨(White.log_integrable ν X U (J ∪ P ∪ W) (Bridge.tags Y)).sub
      (White.log_integrable ν X U (J ∪ P ∪ W) (Bridge.tags (part Y (side W Y.support l)))),hg⟩
  unfold middle at hm
  rw [he] at hm
  have hk : Bridge.tags L ∪ Bridge.tags R ⊆ Bridge.tags Y := by
    rw [← he]
    exact tag_subset Y side_subset
  exact (join X hν hA hB hd (show J ⊆ J ∪ P from subset_union_left)
    (show J ∪ P ⊆ A from subset_union_left) (show W ⊆ B from subset_union_left)
    (tag_site (Y := L) subset_union_right) (tag_site (Y := R) subset_union_right)
    hk (tag_site hs) s hb hm).event E

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered
end
