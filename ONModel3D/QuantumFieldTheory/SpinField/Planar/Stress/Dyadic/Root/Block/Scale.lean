module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Three nested regions at a prescribed physical width. Truncating
the scale to an integer number of cells leaves room on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

def count (L : ℕ) (W : ℝ) : ℕ := ⌊W / width L⌋₊

def core (n : ℕ) : Finset Site := box (8*n)

def interior (n : ℕ) : Finset Site := box (20*n+10)

def shell (n : ℕ) : Finset Site := box (20*n+14) \ interior n

theorem region_box (c : Site) (L m : ℕ) :
    region c L (box m) = move c (box (m * width L + L)) := by
  have he := ball_eq c L 0 m
  have hz : move 0 (box m) = box m := by
    ext x
    simpa only [zero_add] using mem_move (Λ := box m) 0 x
  rw [ball,center,smul_zero,add_zero,hz] at he
  exact he.symm

theorem shell_card (n : ℕ) : (shell n).card ≤ (40*n + 29)^3 := by
  refine (Finset.card_le_card (show shell n ⊆ box (20*n+14) from Finset.sdiff_subset)).trans ?_
  rw [Pressure.box_card]
  exact Nat.pow_le_pow_left (by omega) _

variable {L : ℕ} {W : ℝ}

theorem count_bounds (h : 1000 * (width L : ℝ) ≤ W) :
    1000 ≤ count L W ∧
    (count L W : ℝ) * width L ≤ W ∧ W < ((count L W : ℝ) + 1) * width L := by
  have hp : 0 < (width L : ℝ) := Nat.cast_pos.mpr (width_pos L)
  have hW : 0 ≤ W := le_trans (by positivity) h
  have h₁ : (1000:ℝ) ≤ W / width L := (le_div_iff₀ hp).mpr h
  refine ⟨Nat.le_floor (by simpa using h₁),?_,?_⟩
  · exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  exact (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)

theorem core_contains (h : 1000 * (width L : ℝ) ≤ W) (c : Site) :
    {x : Site | ‖x - c‖ ≤ 3 * W} ⊆ (region c L (core (count L W)) : Set Site) := by
  intro x hx
  change ‖x - c‖ ≤ 3 * W at hx
  rw [core,region_box,Finset.mem_coe,mem_move_box]
  obtain ⟨_,_,hh⟩ := count_bounds h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hx,hh,h,Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) (width L)]

theorem shell_inside (h : 1000 * (width L : ℝ) ≤ W) (c : Site) :
    (region c L (box (20*count L W+14)) : Set Site) ⊆ {x : Site | ‖x - c‖ ≤ 40 * W} := by
  intro x hx
  rw [region_box,Finset.mem_coe,mem_move_box] at hx
  obtain ⟨_,hh,_⟩ := count_bounds h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hx
  have hl : (L : ℝ) ≤ width L := by exact_mod_cast (show L ≤ width L by unfold width; omega)
  change ‖x - c‖ ≤ 40 * W
  linarith only [hx,hh,h,hl,Nat.cast_nonneg (α := ℝ) (width L)]

theorem outside_interior (h : 1000 * (width L : ℝ) ≤ W) (c : Site) :
    {x : Site | ‖x - c‖ ≤ 40 * W}ᶜ ⊆
      (region c L (interior (count L W)) : Set Site)ᶜ := by
  refine Set.compl_subset_compl.mpr (Set.Subset.trans ?_ (shell_inside h c))
  exact Finset.coe_subset.mpr (region_mono (Critical.Cut.box_subset (by omega)))

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
