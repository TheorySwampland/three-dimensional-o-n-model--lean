module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Edge

/-!
# The narrow tubes along the twelve edges

An exit below the cap must leave the transverse square. Both endpoints
then have two coordinates within the tube width of the corresponding
faces of the core.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

def ribbon (u d : ℕ) : Finset Site :=
  (box (u + 8*d + 1)).filter fun x => ∃ i j : Fin 3, i ≠ j ∧
    (u : ℤ) - 1 ≤ |x i| ∧ (u : ℤ) - 1 ≤ |x j|

theorem enters_if_lateral (h : Step x y) (hx : x ∈ slab u 1 b i) (hb : b < 8*w)
    (hl : ∀ k ≠ i.1, |y k| ≤ (u : ℤ)) : y ∈ volume u w := by
  have hs := h.axis_step i
  obtain ⟨hx₁, hx₂, _⟩ := mem_slab.mp hx
  by_cases hu : (u : ℤ) < coord i y
  · exact slab_volume (i := i) (a := 1) (b := 8*w) le_rfl le_rfl
      (mem_slab.mpr ⟨by omega, by omega, hl⟩)
  refine Finset.mem_union_left _ <| Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
  by_cases hk : k = i.1
  · subst k
    have he : coord i y = (u : ℤ) := by omega
    unfold coord at he
    split at he <;> omega
  exact abs_le.mp (hl k hk)

theorem exit_ribbon (h : Step x y) (hx : x ∈ slab u 1 b i) (hb : b < 8*w)
    (hd : b ≤ 8*d) (hy : y ∉ volume u w) : x ∈ ribbon u d ∧ y ∈ ribbon u d := by
  have hl : ¬ ∀ k ≠ i.1, |y k| ≤ (u : ℤ) :=
    fun h' => hy (enters_if_lateral h hx hb h')
  push Not at hl
  obtain ⟨j, hj, hyj⟩ := hl
  have hstep := h.bound j
  have hv := h.axis_step i
  have hx' := (mem_slab.mp hx).1
  have ht : x ∈ box (u + 8*d) := Cut.box_subset (by omega) (slab_box hx)
  have hp : (u : ℤ) - 1 ≤ |x i.1| ∧ (u : ℤ) - 1 ≤ |y i.1| := by
    have hxPos := le_abs_self (x i.1)
    have hxNeg := neg_le_abs (x i.1)
    have hyPos := le_abs_self (y i.1)
    have hyNeg := neg_le_abs (y i.1)
    unfold coord at hv hx'
    split at hv <;> split at hx' <;> omega
  have hxj := le_abs_self (x j)
  have hxj' := neg_le_abs (x j)
  have hyj' := lt_abs.mp hyj
  exact ⟨Finset.mem_filter.mpr ⟨Cut.box_subset (by omega) ht, i.1, j, hj.symm, hp.1, by omega⟩,
    Finset.mem_filter.mpr ⟨h.in_box ht, i.1, j, hj.symm, hp.2, by omega⟩⟩

theorem ribbon_near (hx : x ∈ ribbon u d) : x ∈ box (u + 8*d + 1) :=
  (Finset.mem_filter.mp hx).1

theorem ribbon_far (hx : x ∈ ribbon u d) : (u : ℝ) - 1 ≤ ‖x‖ := by
  obtain ⟨_, i, _, _, hi, _⟩ := Finset.mem_filter.mp hx
  refine le_trans ?_ (norm_le_pi_norm x i)
  rw [Int.norm_eq_abs]
  exact_mod_cast hi

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
