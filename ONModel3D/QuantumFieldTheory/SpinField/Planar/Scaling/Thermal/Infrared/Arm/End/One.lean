module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Definition

/-! Conditional charge for a single endpoint patch. The critical
transverse bound dominates the response throughout the heated range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Angle
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Tail
open Stage
open XY.Current (internalBonds)
open Rewire (probability)
open Classical

variable {A Ω U D : Finset Site} {m : Stage} {H : Finset (BondState A)} {β C T : ℝ}

theorem one (hβ : 0 ≤ β) (g : m.Good A Ω) (v : m.Valid U H) (hs : Disjoint D m.F)
    (hc : Response β Ω (U ∩ D) (U ∩ m.F) C) :
    (∑ ω ∈ H, if m.hit U D ω then probability β (XY.freeLaw β Ω) ω else 0) ≤
      2 * C * ∑ ω ∈ H, probability β (XY.freeLaw β Ω) ω := by
  let S := region Ω (U ∩ D)
  let F := region Ω (U ∩ m.F)
  let M := middle Ω U D m.F
  have hms : Disjoint M S :=
    Finset.disjoint_left.mpr fun _ hm he => (mem_middle.mp hm).2.1
      (Finset.mem_inter.mp (mem_region.mp he)).2
  have hmf : Disjoint M F :=
    Finset.disjoint_left.mpr fun _ hm he => (mem_middle.mp hm).2.2
      (Finset.mem_inter.mp (mem_region.mp he)).2
  have hsf : Disjoint S F :=
    region_disjoint (hs.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hJ : 0 ≤ (fun _ : ↥(internalBonds Ω) => β) := fun _ => hβ
  have h₁ : ∀ ω τ : BondState A, ω m.i = τ m.i → (ω ∈ H ↔ τ ∈ H) :=
    fun _ _ h => v.congr (fun e _ => congrFun h e)
  have h₂ (ω τ : BondState A) (h : ω m.i = τ m.i) :
      (ω ∈ H ∧ m.hit U D ω) ↔ (τ ∈ H ∧ m.hit U D τ) :=
    and_congr (h₁ _ _ h) (hit_congr h)
  apply le_of_mul_le_mul_left _ (scale_pos β Ω)
  rw [mul_left_comm (scale β Ω) (2 * C)]
  have hH : H = Finset.univ.filter (· ∈ H) := by ext; simp
  conv_lhs => rw [hH, Finset.sum_filter]; simp only [← ite_and]
  conv_rhs => rw [hH, Finset.sum_filter]
  rw [End.law hβ g.inc m.i _ h₂, End.law hβ g.inc m.i _ h₁]
  refine FK.total_le (R := inside U) (P := fun b => m.hit U D (restrictTable g.inc b))
    hJ hms hmf hsf (fun e he => ⟨in_partition D he.1, in_partition D he.2⟩)
    ?_ (v.restrict g.inc) (fun b hb e he => g.sealed v D b hb e (by
      have hn : ¬ inside U e := fun hh => he (ite_eq_left hh)
      rw [FK.outer, FK.splice, ite_eq_right hn]
      exact NonGaussian.Threshold.betaChi_pos.ne')) (g.blocked v hs)
  intro t ht
  refine le_trans (cross_mono _ _ (FK.inner_nonneg hJ) (FK.inner_le hJ)
    (show 0 ≤ pinField S t from fun _ => ite_nonneg ht.le le_rfl)
    (show 0 ≤ pinField F t from fun _ => ite_nonneg ht.le le_rfl) le_rfl le_rfl ?_) ?_
  · intro i
    by_cases hi : i ∈ S
    · rw [pinField, pinField, ite_eq_right (Finset.disjoint_left.mp hsf hi), mul_zero]
    · rw [pinField, ite_eq_right hi, zero_mul]
  · unfold S F
    rw [pinField_region, pinField_region]
    exact hc t ht

theorem small (hβ : 0 ≤ β) (hle : β ≤ NonGaussian.betaChi) (g : m.Good A Ω)
    (hs : Disjoint D m.F) (ht : 0 < T)
    (hc : ∀ U ⊆ m.V, UniformCross Ω (U ∩ D) (U ∩ m.F) (1 / (4 * T))) :
    m.Small (probability β (XY.freeLaw β Ω) (A := A)) T D := by
  intro U H h
  have hu := response_of_critical (hc U h.subset)
    (hs.mono Finset.inter_subset_right Finset.inter_subset_right) hβ hle
  refine (mul_le_mul_of_nonneg_left (one hβ g h hs hu) (by positivity)).trans_eq ?_
  rw [← mul_assoc, show 2 * T * (2 * (1 / (4 * T))) = 1 by field_simp; ring, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.End
end
