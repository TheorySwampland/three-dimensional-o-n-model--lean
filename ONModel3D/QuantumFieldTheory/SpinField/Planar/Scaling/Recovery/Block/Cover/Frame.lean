module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Cube

/-! A margin of three small radii around either separating surface stays in
the prescribed inner rectangle or the outer strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {e : Site × Site} {x y : Site} {r k n M : ℕ}

theorem margin (hx : x ∈ neighborhood (rect e)) (a : Fin 3) :
    e.1 a - 1 ≤ x a ∧ x a ≤ e.2 a + 1 := by
  rcases Finset.mem_union.mp hx with h|h
  · have := mem_rect.mp h a
    omega
  obtain ⟨z,hz,he⟩ : ∃ z ∈ incidentBonds (rect e), x = z.1 ∨ x = target z := by
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact ⟨z,hz,.inl rfl⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact ⟨z,hz,.inr rfl⟩
  have hd : z.1 a ≤ target z a ∧ target z a ≤ z.1 a + 1 := by
    by_cases ha : a = z.2 <;> simp [target,ha]
  rcases mem_incident.mp hz with hh|hh <;> have := mem_rect.mp hh a <;>
    rcases he with rfl|rfl <;> omega

theorem extent (h : Size e n M) (hn : k ≤ n) (hp : 1 ≤ n)
    (hx : ∀ i, e.1 i - k - 1 ≤ x i ∧ x i ≤ e.2 i + k + 1) :
    x ∈ move e.1 (box ((M+2)*n)) := by
  refine mem_cube.mpr fun i => ?_
  have hw := (h i).2
  have hm : 0 ≤ (M:ℤ)*n := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi := hx i
  rw [Nat.add_mul]
  push_cast
  omega

theorem inner_room (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hx : x ∈ neighborhood (rect (erode e k))) (hy : y ∈ move x (box (3*r))) :
    y ∈ rect (erode e (k/2)) := by
  refine mem_rect.mpr fun i => ?_
  have hz := mem_cube.mp hy i
  have hw := margin hx i
  simp only [erode] at hw ⊢
  omega

theorem outer_room (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hx : x ∈ neighborhood (rect (inflate e k)) \ rect (inflate e k))
    (hy : y ∈ move x (box (3*r))) :
    y ∈ rect (inflate e (2*k)) \ rect (inflate e (k/2)) := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨mem_rect.mpr fun i => ?_,fun h => hb (mem_rect.mpr fun i => ?_)⟩
  · have hz := mem_cube.mp hy i
    have hw := margin ha i
    simp only [inflate] at hw ⊢
    omega
  have hz := mem_cube.mp hy i
  have hw := mem_rect.mp h i
  simp only [inflate] at hw ⊢
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover
end
