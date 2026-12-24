module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Layer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A periodic prism whose length is a multiple of `n + 1` is cut by planes at
this distance. Between two planes there are `n` layers, which form a layered
graph with the couplings of the prism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open FixedCenter.Large (prismMap)

variable {k n M : ℕ} {β : ℝ}


/-- A periodic square cross-section. -/
abbrev Plate (M : ℕ) : Type := ZMod M × ZMod M

/-- The layers between two planes. -/
abbrev Layers (n M : ℕ) : Type := Fin n × Plate M

/-- The time coordinate of the layer `r` in the period `s`. -/
def level (n : ℕ) (s : Fin k) (r : Fin (n+1)) : ZMod (k*(n+1)) := ((s.val*(n+1) + r.val : ℕ) : ZMod _)

theorem level_injective {s s' : Fin k} {r r' : Fin (n+1)} (h : level n s r = level n s' r') :
    s = s' ∧ r = r' := by
  have hb (s : Fin k) (r : Fin (n+1)) : s.val*(n+1) + r.val < k*(n+1) := by
    have h1 := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt s.isLt)
    have h2 := r.isLt
    rw [Nat.succ_mul] at h1
    omega
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rw [Nat.mod_eq_of_lt (hb s r), Nat.mod_eq_of_lt (hb s' r')] at h1
  have hd (s : Fin k) (r : Fin (n+1)) : (s.val*(n+1) + r.val) / (n+1) = s.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt r.isLt, add_zero]
  have h2 : s.val = s'.val := by rw [← hd s r, h1, hd]
  exact ⟨Fin.ext h2, Fin.ext (by rw [h2] at h1; omega)⟩

variable [NeZero M] [NeZero (k*(n+1))]

/-- The sites of the prism outside and on the planes. -/
def cells (k n M : ℕ) [NeZero M] [NeZero (k*(n+1))] :
    (Fin k × Layers n M) ⊕ (Fin k × Plate M) ≃ ZMod (k*(n+1)) × Plate M :=
  Equiv.ofBijective (Sum.elim (fun p => (level n p.1 p.2.1.succ, p.2.2))
    (fun p => (level n p.1 0, p.2))) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · rintro (⟨s,r,y⟩ | ⟨s,y⟩) (⟨s',r',y'⟩ | ⟨s',y'⟩) h
        · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
          obtain ⟨h3, h4⟩ : s = s' ∧ r.succ = r'.succ := level_injective h1
          have h5 : y = y' := h2
          rw [h3, Fin.succ_injective _ h4, h5]
        · exact absurd (level_injective (Prod.ext_iff.mp h).1).2 (Fin.succ_ne_zero r)
        · exact absurd (level_injective (Prod.ext_iff.mp h).1).2.symm (Fin.succ_ne_zero r')
        · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
          have h3 : s = s' := (level_injective h1).1
          have h5 : y = y' := h2
          rw [h3, h5]
      · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
        ring)

theorem cells_free (p : Fin k × Layers n M) :
    cells k n M (.inl p) = (level n p.1 p.2.1.succ, p.2.2) := rfl

theorem cells_plane (p : Fin k × Plate M) : cells k n M (.inr p) = (level n p.1 0, p.2) := rfl

/-- The step along a direction within the section. -/
def lateral (d : Fin 3) : Plate M := (if d = 1 then 1 else 0, if d = 2 then 1 else 0)

omit [NeZero M] [NeZero (k*(n+1))] in
theorem target_time {L : ℕ} (a : ZMod L) (y : Plate M) :
    FixedCenter.Large.target (prismMap L M) ((a,y),0) = (a+1,y) := by
  simp [FixedCenter.Large.target, prismMap]

omit [NeZero M] [NeZero (k*(n+1))] in
theorem target_lateral {L : ℕ} (a : ZMod L) (y : Plate M) {d : Fin 3} (hd : d ≠ 0) :
    FixedCenter.Large.target (prismMap L M) ((a,y),d) = (a, y + lateral d) := by
  have h (c : Fin 3) (hc : c ≠ 0) : ((Pi.single d (1:ℤ) : Site) c) = if d = c then 1 else 0 := by
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have h0 : ((Pi.single d (1:ℤ) : Site) 0) = 0 := by
    rw [Pi.single_apply, ite_eq_right hd.symm]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change a + (((Pi.single d (1:ℤ) : Site) 0 : ℤ) : ZMod L) = a
    rw [h0, Int.cast_zero, add_zero]
  · change y.1 + (((Pi.single d (1:ℤ) : Site) 1 : ℤ) : ZMod M) = y.1 + (lateral d).1
    rw [h 1 (by decide)]
    simp [lateral]
  · change y.2 + (((Pi.single d (1:ℤ) : Site) 2 : ℤ) : ZMod M) = y.2 + (lateral d).2
    rw [h 2 (by decide)]
    simp [lateral]

omit [NeZero M] [NeZero (k*(n+1))] in
theorem level_succ (s : Fin k) (r : Fin n) : level n s r.succ = level n s r.castSucc + 1 := by
  simp only [level, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

omit [NeZero M] [NeZero (k*(n+1))] in
/-- The layer after the last one lies on a plane. -/
theorem level_last (s : Fin k) : ∃ s' : Fin k, level n s (Fin.last n) + 1 = level n s' 0 := by
  have hk : 0 < k := s.pos
  refine ⟨⟨(s.val+1) % k, Nat.mod_lt _ hk⟩, ?_⟩
  have h1 : level n s (Fin.last n) + 1 = (((s.val+1)*(n+1) : ℕ) : ZMod (k*(n+1))) := by
    simp only [level, Fin.val_last]
    push_cast
    ring
  have h2 : level n (⟨(s.val+1) % k, Nat.mod_lt _ hk⟩ : Fin k) 0 =
      ((((s.val+1) % k)*(n+1) : ℕ) : ZMod (k*(n+1))) := by
    simp [level]
  rw [h1, h2, ZMod.natCast_eq_natCast_iff']
  rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
