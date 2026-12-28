module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair

/-! Split the field at the second endpoint while the first is already
wired. The Ward row gives the magnetization at that first root. Each
term is nonnegative and its transverse factor can only increase on
retaining a single patch. Overlaps require no choice of a partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch

open StatisticalMechanics Stiffness.Slab
open NonGaussian

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype J]

/-- An axial field supported on the second endpoint. -/
def field (S : Finset V) (t : ℝ) (x : V) : ℝ := if x ∈ S then t else 0

variable (g : Bridge.Graph V E) (x : V)

def magnet (S : Finset V) (t : ℝ) : ℝ :=
  LeeYang.mean (act (N := 2) 0 g.left g.right g.coupling (field S t))
    (fun σ => (σ x).val 0)

private def row (S : Finset V) (t : ℝ) (y : V) : ℝ :=
  field S t y * kernel (N := 2) 0 1 g.left g.right g.coupling (field S t) x y

private theorem ward (S : Finset V) (t : ℝ) :
    magnet g x S t = ∑ y, row g x S t y :=
  kernel_ward (N := 2) (i := 0) (j := 1) (by decide) x

private theorem row_nonneg {t : ℝ} (ht : 0 ≤ t) (S : Finset V) (y : V) :
    0 ≤ row g x S t y :=
  mul_nonneg (ite_nonneg ht le_rfl) (kernel_nonneg (by decide) g.nonneg _ _)

private theorem row_le {t : ℝ} (ht : 0 ≤ t) {S B : Finset V} (hs : S ⊆ B)
    {y : V} (hy : y ∈ S) : row g x B t y ≤ row g x S t y := by
  have hfield (z : V) : field S t z ≤ field B t z := by
    by_cases hz : z ∈ S
    · rw [field, field, ite_eq_left hz, ite_eq_left (hs hz)]
    rw [field, ite_eq_right hz]
    exact ite_nonneg ht le_rfl
  have hxy : field B t y = field S t y := by
    rw [field, field, ite_eq_left hy, ite_eq_left (hs hy)]
  rw [row, row, hxy]
  exact mul_le_mul_of_nonneg_left
    (kernel_anti (by decide) (by decide) (by decide) g.nonneg
      (fun _ => ite_nonneg ht le_rfl) hfield x y) (ite_nonneg ht le_rfl)

/-- Finite-field cover inequality at a single test vertex. -/
theorem magnet_split (B : Finset V) (F : J → Finset V) (hF : ∀ i, F i ⊆ B)
    (hc : ∀ y ∈ B, ∃ i, y ∈ F i) {t : ℝ} (ht : 0 ≤ t) :
    magnet g x B t ≤ ∑ i, magnet g x (F i) t := by
  simp_rw [ward]
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp (i : J) (_ : i ∈ Finset.univ) := row_nonneg g x ht (F i) y
  by_cases hy : y ∈ B
  · obtain ⟨i, hi⟩ := hc y hy
    exact (row_le g x ht (hF i) hi).trans (Finset.single_le_sum hp (Finset.mem_univ i))
  rw [row, field, ite_eq_right hy, zero_mul]
  exact Finset.sum_nonneg hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
