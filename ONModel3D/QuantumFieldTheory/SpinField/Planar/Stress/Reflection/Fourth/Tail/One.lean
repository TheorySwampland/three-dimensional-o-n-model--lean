module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Safety
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! # A single patch on a specified exploration history -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal)

namespace Stage

variable {A Ω U D : Finset Site} {m : Stage} {ω τ : BondState A}
    {H : Finset (BondState A)}

variable {C T : ℝ}

theorem law (h : A ⊆ Ω) (i : Fin 2) (P : BondState A → Prop) [DecidablePred P]
    (hc : ∀ ω τ, ω i = τ i → (P ω ↔ P τ)) :
    normalizer Ω * (∑ ω, if P ω then Band.weight (Report.freeLaw Ω) ω else 0) =
      FK.total (start Ω) (stop Ω) (fun _ => betaChi) (fun b => P (restrictTable h b)) := by
  refine Eq.trans ?_ (probability h i (fun b => P (fun _ => b)))
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun ω _ => ?_)
  by_cases hω : P ω
  · rw [ite_eq_left hω, ite_eq_left ((hc ω (fun _ => ω i) rfl).mp hω)]
  · rw [ite_eq_right hω, ite_eq_right (mt (hc ω (fun _ => ω i) rfl).mpr hω)]

theorem in_partition {e : ↥Ω} (D : Finset Site) (he : e.val ∈ U) :
    e ∈ middle Ω U D m.F ∪ region Ω (U ∩ D) ∪ region Ω (U ∩ m.F) := by
  simp only [Finset.mem_union, mem_middle, mem_region, Finset.mem_inter]
  tauto

theorem Good.one (g : m.Good A Ω) (v : m.Valid U H) (hs : Disjoint D m.F)
    (hc : UniformCross Ω (U ∩ D) (U ∩ m.F) C) :
    (∑ ω ∈ H, if m.hit U D ω then Band.weight (Report.freeLaw Ω) ω else 0) ≤
      2 * C * ∑ ω ∈ H, Band.weight (Report.freeLaw Ω) ω := by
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
  have hJ : 0 ≤ (fun _ : ↥(internalBonds Ω) => betaChi) := fun _ => Threshold.betaChi_pos.le
  have h₁ : ∀ ω τ : BondState A, ω m.i = τ m.i → (ω ∈ H ↔ τ ∈ H) :=
    fun _ _ h => v.congr (fun e _ => congrFun h e)
  have h₂ (ω τ : BondState A) (h : ω m.i = τ m.i) :
      (ω ∈ H ∧ m.hit U D ω) ↔ (τ ∈ H ∧ m.hit U D τ) :=
    and_congr (h₁ _ _ h) (hit_congr h)
  apply le_of_mul_le_mul_left _ (normalizer_pos Ω)
  rw [mul_left_comm (normalizer Ω) (2 * C)]
  have hH : H = Finset.univ.filter (· ∈ H) := by ext; simp
  conv_lhs => rw [hH, Finset.sum_filter]; simp only [← ite_and]
  conv_rhs => rw [hH, Finset.sum_filter]
  rw [law g.inc m.i _ h₂, law g.inc m.i _ h₁]
  refine FK.total_le (R := inside U) (P := fun b => m.hit U D (restrictTable g.inc b))
    hJ hms hmf hsf (fun e he => ⟨in_partition D he.1, in_partition D he.2⟩)
    ?_ (v.restrict g.inc) (g.sealed v D) (g.blocked v hs)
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

theorem Good.small (g : m.Good A Ω) (hs : Disjoint D m.F) (ht : 0 < T)
    (hc : ∀ U ⊆ m.V, UniformCross Ω (U ∩ D) (U ∩ m.F) (1 / (4 * T))) :
    m.Small (Band.weight (Report.freeLaw Ω) (A := A)) T D := by
  intro U H h
  refine (mul_le_mul_of_nonneg_left (g.one h hs (hc _ h.subset)) (by positivity)).trans_eq ?_
  rw [← mul_assoc, show 2 * T * (2 * (1 / (4 * T))) = 1 by field_simp; ring, one_mul]

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
