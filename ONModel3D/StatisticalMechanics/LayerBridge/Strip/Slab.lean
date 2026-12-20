module

public import ONModel3D.StatisticalMechanics.LayerBridge.Face
public import ONModel3D.StatisticalMechanics.LayerBridge.Wall
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Cell

/-! Thickened parallel sections and their unit shells, os/vector/bridge.md,
lines 21, 40–48 and 52–59. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open LayerChain Prism PhaseDiagram.Pressure

def slab (k : Fin 3) (L : ℕ) (t : ℤ) (w : ℕ) : Finset Site :=
  column k (face k (L+w)) (t-w) (2*w)

def shell (k : Fin 3) (L : ℕ) (t : ℤ) (w : ℕ) : Finset Site :=
  slab k L t (w+1) \ slab k L t w

theorem mem_slab {x : Site} {k : Fin 3} {L : ℕ} {t : ℤ} {w : ℕ} :
    x ∈ slab k L t w ↔ |x k - t| ≤ (w : ℤ) ∧
      ∀ j, j ≠ k → |x j| ≤ (L : ℤ) + w := by
  rw [slab, mem_column_iff (face_flat k (L+w)), face, Finset.mem_filter, box_mem_iff]
  constructor
  · rintro ⟨hl, hu, hx, _⟩
    refine ⟨abs_le.mpr (by omega), fun j hj => abs_le.mpr ?_⟩
    simpa only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, Nat.cast_add] using hx j
  · rintro ⟨hk, hx⟩
    obtain ⟨hl, hu⟩ := abs_le.mp hk
    refine ⟨by omega, by omega, fun j => ?_, by simp⟩
    by_cases hj : j = k
    · simp [hj]
      omega
    · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, Nat.cast_add] using
        abs_le.mp (hx j hj)

theorem slab_mono (k : Fin 3) (L : ℕ) (t : ℤ) {w v : ℕ} (h : w ≤ v) :
    slab k L t w ⊆ slab k L t v := by
  intro x hx
  obtain ⟨hk, hr⟩ := mem_slab.mp hx
  exact mem_slab.mpr ⟨hk.trans (by omega), fun j hj => (hr j hj).trans (by omega)⟩

theorem neighborhood_slab (k : Fin 3) (L : ℕ) (t : ℤ) (w : ℕ) :
    neighborhood (slab k L t w) ⊆ slab k L t (w+1) := by
  have he := neighborhood_inner k (L+w) (t-w-1) (2*w)
  rw [sub_add_cancel] at he
  intro x hx
  apply (mem_column_iff (face_flat k (L+(w+1)))).mpr
  rcases Finset.mem_union.mp (he hx) with hc | hw
  · obtain ⟨hl, hu, hf⟩ := (mem_column_iff (face_flat k (L+w))).mp hc
    exact ⟨by omega, by omega, face_mono k (by omega) hf⟩
  · have hflat : ∀ y ∈ face k (L+w+1) \ face k (L+w), y k = 0 :=
      fun y hy => face_flat k _ y (Finset.mem_sdiff.mp hy).1
    obtain ⟨hl, hu, hf⟩ := (mem_column_iff hflat).mp hw
    exact ⟨by omega, by omega, (Finset.mem_sdiff.mp hf).1⟩

theorem slab_zero (k : Fin 3) (L : ℕ) (t : ℤ) :
    slab k L t 0 = level k (face k L) t := by simp [slab, column_zero]

theorem cell_subset_slab (k : Fin 3) (L : ℕ) (t : ℤ) (w : ℕ)
    {x : Site} (hx : x ∈ level k (face k L) t) : Patch.cell w x ⊆ slab k L t w := by
  rw [← slab_zero, mem_slab] at hx
  intro y hy
  have hk := abs_le.mp hx.1
  have hyk := Patch.mem_cell.mp hy k
  refine mem_slab.mpr ⟨abs_le.mpr (by omega), fun j hj => abs_le.mpr ?_⟩
  have hxj := abs_le.mp (hx.2 j hj)
  have hyj := Patch.mem_cell.mp hy j
  omega

theorem slab_move (k : Fin 3) (L : ℕ) (t : ℤ) (w : ℕ) :
    slab k L t w = move (Pi.single k t) (slab k L 0 w) := by
  ext x
  change x ∈ slab k L t w ↔ x ∈ level k (slab k L 0 w) t
  rw [mem_level, mem_slab, mem_slab, Pi.sub_apply, Pi.single_eq_same, sub_zero]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
    simp [hj]

theorem slab_card (k : Fin 3) (L : ℕ) (t : ℤ) (w : ℕ) :
    (slab k L t w).card = (2*w+1) * (2*(L+w)+1)^2 := by
  rw [slab, column_card (face_flat _ _), face_card]

theorem slab_disjoint (k : Fin 3) (L : ℕ) {s t : ℤ} {w v : ℕ}
    (h : (w : ℤ) + v < |s - t|) : Disjoint (slab k L s w) (slab k L t v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hs := abs_le.mp (mem_slab.mp hx).1
  have ht := abs_le.mp (mem_slab.mp hy).1
  exact h.not_ge (abs_le.mpr (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
