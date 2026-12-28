module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Block
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Grid.Partition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Sided

/-! A closed sampling window has side length `6*t+1`. Shift the
last half-open cell on each axis inward to keep the cap valid
throughout every block used in the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics.PhaseDiagram
open NonGaussian.Encounter (cube child mem_cube exists_child)
open NonGaussian.Relative (block)
open Twist.Row.Jump (tile mem_tile)

theorem block_cover {t : ℕ} (ht : 1 ≤ t) (z : Site) :
    ∃ o : (Fin 3 → Fin 7) → Site, (∀ i, cube (o i) t ⊆ tile t z) ∧
      ∀ x ∈ tile t z, ∃ i, x ∈ cube (o i) t := by
  let a : Site := fun k => z k - 3*(t:ℤ)
  let o : (Fin 3 → Fin 7) → Site := fun i k =>
    min (child a t i k) (z k + 2*(t:ℤ) + 1)
  refine ⟨o,?_,?_⟩
  · intro i x hx
    refine mem_tile.mpr ((Pressure.box_mem_iff _ _).mpr fun k => ?_)
    have h := mem_cube.mp hx k
    rw [Pi.sub_apply]
    unfold o child a at h
    omega
  intro x hx
  have hh := (Pressure.box_mem_iff _ _).mp (mem_tile.mp hx)
  have h : x ∈ cube a (7*t) := by
    refine mem_cube.mpr fun k => ?_
    have hk := hh k
    rw [Pi.sub_apply] at hk
    unfold a
    omega
  obtain ⟨i,hi⟩ := exists_child ht h
  refine ⟨i,mem_cube.mpr fun k => ?_⟩
  have hk := hh k
  rw [Pi.sub_apply] at hk
  have hu := mem_cube.mp hi k
  unfold o
  omega

/-- The cost of a whole window is at most 343 times the cost of one
internal block, with no condition on the mass outside the window. -/
theorem tile_sum {N : ℕ} {z : Site} {g : Site → ℝ} {C : ℝ}
    (hg : ∀ i, 0 ≤ g i)
    (h : ∀ o : Site, block o N ⊆ tile (2^N) z → ∑ i ∈ block o N, g i ≤ C) :
    ∑ i ∈ tile (2^N) z, g i ≤ 343*C := by
  obtain ⟨o,ho,hc⟩ := block_cover (show 1 ≤ (2:ℕ)^N from one_le_pow₀ one_le_two) z
  refine (Decay.Deficit.Source.cover_sum hc hg).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h (o i) (ho i)).trans_eq ?_
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
