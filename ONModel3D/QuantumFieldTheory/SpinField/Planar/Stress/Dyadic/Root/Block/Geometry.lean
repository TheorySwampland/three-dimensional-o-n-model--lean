module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition

/-! Disjoint odd cubes form an exact partition of the lattice, with
integer labels for both positive and negative sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

open StatisticalMechanics.PhaseDiagram

variable {c x y i j : Site} {L m : ℕ}

/-- Division after shifting the left endpoint of the central tile to zero. -/
def index (c : Site) (L : ℕ) (x : Site) : Site :=
  fun a => (x a - c a + L) / (width L : ℤ)

theorem index_mem (c : Site) (L : ℕ) (x : Site) :
    x ∈ tile c L (index c L x) := by
  rw [tile,mem_move_box,← Critical.mem_box_norm,Pressure.box_mem_iff]
  intro a
  simp only [Pi.sub_apply,center,Pi.add_apply,nsmul_eq_mul]
  let t : ℤ := x a - c a + L
  have hw : 0 < (width L : ℤ) := by exact_mod_cast width_pos L
  have he : (width L : ℤ) = 2 * L + 1 := by simp [width]
  have hn := Int.emod_nonneg t hw.ne'
  have hu := Int.emod_lt_of_pos t hw
  have hh := Int.emod_add_mul_ediv t (width L)
  change -(L : ℤ) ≤ x a - (c a + (width L : ℤ) * (t / width L)) ∧
    x a - (c a + (width L : ℤ) * (t / width L)) ≤ L
  have ht : t = x a - c a + L := rfl
  omega

theorem tile_cover (c : Site) (L : ℕ) (x : Site) : ∃ i, x ∈ tile c L i :=
  ⟨_,index_mem c L x⟩

theorem norm_discrete (h : ‖x‖ < (m : ℝ) + 1) : ‖x‖ ≤ (m : ℝ) := by
  rw [← Critical.mem_box_norm,Pressure.box_mem_iff]
  intro a
  have hx := (norm_le_pi_norm x a).trans_lt h
  rw [Int.norm_eq_abs] at hx
  have he : |x a| < (m : ℤ) + 1 := by exact_mod_cast hx
  exact abs_le.mp (Int.lt_add_one_iff.mp he)

theorem tile_dist (h : x ∈ tile c L i) : dist x (center c L i) ≤ (L : ℝ) := by
  rw [dist_eq_norm]
  exact (mem_move_box ..).mp h

theorem tile_bound (hx : x ∈ tile c L i) (hy : y ∈ tile c L j)
    (h : ‖x - y‖ ≤ (m : ℝ) * width L) : ‖i - j‖ ≤ (m : ℝ) := by
  apply norm_discrete
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (width L))
  have ht := dist_triangle (center c L i) x (center c L j)
  have hu := dist_triangle x y (center c L j)
  rw [center_dist,dist_comm (center c L i)] at ht
  rw [← dist_eq_norm] at h
  have hw : (width L : ℝ) = 2 * L + 1 := by simp [width]
  linarith only [ht,hu,h,tile_dist hx,tile_dist hy,hw]

theorem tile_near (hx : x ∈ tile c L i) (hy : y ∈ tile c L j)
    (h : ‖x - y‖ ≤ (width L : ℝ)) : ‖i - j‖ ≤ 1 := by
  simpa using tile_bound (m := 1) hx hy (by simpa using h)

theorem tile_unique (hx : x ∈ tile c L i) (hy : x ∈ tile c L j) : i = j := by
  have he := tile_bound (m := 0) hx hy (by simp)
  have hh : ‖i - j‖ ≤ 0 := by simpa using he
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

theorem tile_disjoint (c : Site) (L : ℕ) : Pairwise (fun i j => Disjoint (tile c L i) (tile c L j)) :=
  fun _ _ hij => Finset.disjoint_left.mpr fun _ hi hj => hij (tile_unique hi hj)

theorem mem_tile : x ∈ tile c L i ↔ index c L x = i :=
  ⟨fun hx => tile_unique (index_mem c L x) hx,fun h => h ▸ index_mem c L x⟩

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
