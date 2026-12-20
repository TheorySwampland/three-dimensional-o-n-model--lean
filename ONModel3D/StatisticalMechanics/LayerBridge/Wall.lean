module

public import ONModel3D.StatisticalMechanics.Prism.Ends
public import ONModel3D.StatisticalMechanics.LayerChain.Cube
public import ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.Tactic.Abel

/-! The side wall and two end faces of a finite column, ising-ii/lateral.md,
lines 57–73, and os/vector/bridge.md, lines 97–105. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open LayerChain Prism PhaseDiagram.Pressure

def wall (k : Fin 3) (L : ℕ) (t : ℤ) (n : ℕ) : Finset Site :=
  column k (face k (L+1) \ face k L) t n

variable {k : Fin 3} {L : ℕ} {t : ℤ} {n : ℕ} {x : Site}

private theorem exterior_step {D : Finset Site} (hx : x ∈ neighborhood D) (hn : x ∉ D) :
    ∃ y ∈ D, ∃ i : Fin 3, x = y + Pi.single i 1 ∨ x = y - Pi.single i 1 := by
  rcases Finset.mem_union.mp ((Finset.mem_union.mp hx).resolve_left hn) with hs | ht
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨target e, (mem_incident.mp he).resolve_left hn, e.2,
      .inr (add_sub_cancel_right _ _).symm⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨e.1, (mem_incident.mp he).resolve_right hn, e.2, .inl rfl⟩

theorem exterior_column (hx : x ∈ neighborhood (column k (face k L) t n))
    (hn : x ∉ column k (face k L) t n) :
    x ∈ level k (face k L) (t-1) ∪ level k (face k L) (t+n+1) ∪ wall k L t n := by
  obtain ⟨y, hy, i, he⟩ := exterior_step hx hn
  obtain ⟨hl, hu, hf⟩ := (mem_column_iff (face_flat k L)).mp hy
  by_cases hi : i = k
  · subst i
    have hk : x k = y k + 1 ∨ x k = y k - 1 := by
      rcases he with h | h <;> simp [h]
    have heq : x - Pi.single k (x k) = y - Pi.single k (y k) := by
      funext j
      by_cases hj : j = k
      · simp [hj]
      · rcases he with h | h <;> simp [h, hj]
    have hf' : x - Pi.single k (x k) ∈ face k L := heq.symm ▸ hf
    have hout : ¬(t ≤ x k ∧ x k ≤ t + n) :=
      fun h => hn ((mem_column_iff (face_flat k L)).mpr ⟨h.1, h.2, hf'⟩)
    apply Finset.mem_union_left
    rw [Finset.mem_union, mem_level_iff (face_flat k L), mem_level_iff (face_flat k L)]
    exact (show x k = t-1 ∨ x k = t+n+1 by omega).imp (fun h => ⟨h, hf'⟩) (fun h => ⟨h, hf'⟩)
  · have hk : x k = y k := by
      rcases he with h | h <;> simp [h, Ne.symm hi]
    have hb : x - Pi.single k (x k) ∈ box (L+1) := by
      have hs := step_mem_box_succ (Finset.mem_filter.mp hf).1 i
      rw [hk]
      rcases he with h | h
      · rw [h, show y + Pi.single i 1 - Pi.single k (y k) =
            y - Pi.single k (y k) + Pi.single i 1 by abel]
        exact hs.1
      · rw [h, show y - Pi.single i 1 - Pi.single k (y k) =
            y - Pi.single k (y k) - Pi.single i 1 by abel]
        exact hs.2
    apply Finset.mem_union_right
    apply (mem_column_iff (B := face k (L+1) \ face k L)
      (fun _ h => face_flat k (L+1) _ (Finset.mem_sdiff.mp h).1)).mpr
    refine ⟨by omega, by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb, by simp⟩, ?_⟩⟩
    exact fun h => hn ((mem_column_iff (face_flat k L)).mpr ⟨by omega, by omega, h⟩)

theorem neighborhood_column (k : Fin 3) (L : ℕ) (t : ℤ) (n : ℕ) :
    neighborhood (column k (face k L) t n) ⊆ column k (face k L) t n ∪
      (level k (face k L) (t-1) ∪ level k (face k L) (t+n+1) ∪ wall k L t n) := by
  intro x hx
  exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr (exterior_column hx))

theorem exterior_inner_faces (hx : x ∈ neighborhood (column k (face k L) (t+1) n))
    (hn : x ∉ column k (face k L) (t+1) n) :
    x ∈ level k (face k L) t ∪ level k (face k L) (t+(n+1:ℕ)+1) ∪ wall k L (t+1) n := by
  simpa only [add_sub_cancel_right, show t+1+(n:ℤ) = t+(n+1:ℕ) by omega] using
    exterior_column hx hn

theorem neighborhood_inner (k : Fin 3) (L : ℕ) (t : ℤ) (n : ℕ) :
    neighborhood (column k (face k L) (t+1) n) ⊆
      column k (face k L) t (n+2) ∪ wall k L (t+1) n := by
  intro x hx
  rw [column_succ k _ t (n+1), column_split_front]
  by_cases hn : x ∈ column k (face k L) (t+1) n
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hn))
  · have he := exterior_inner_faces hx hn
    simp only [Finset.mem_union] at he ⊢
    tauto

theorem exterior_inner (hx : x ∈ neighborhood (column k (face k L) (t+1) n))
    (hn : x ∉ column k (face k L) t (n+2)) : x ∈ wall k L (t+1) n :=
  (Finset.mem_union.mp (neighborhood_inner k L t n hx)).resolve_left hn

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
