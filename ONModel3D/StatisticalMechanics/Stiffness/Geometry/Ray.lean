module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Linarith

/-! The coordinate rays from the two ends of a bond. Rays which do not point to
the other end are disjoint, and every ray from inside a cube meets every
surrounding shell, continuity/span.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {u v c : Site} {d e : Fin 3 × Bool} {s t l r : ℕ}

/-- A signed coordinate vector. -/
def axis (d : Fin 3 × Bool) : Site := fun k => if k = d.1 then (if d.2 then 1 else -1) else 0

/-- The opposite signed direction. -/
def opposite (d : Fin 3 × Bool) : Fin 3 × Bool := (d.1, !d.2)

/-- The site at distance `t` along a coordinate ray. -/
def ray (u : Site) (d : Fin 3 × Bool) (t : ℕ) : Site := fun k => u k + t * axis d k

theorem ray_zero (u : Site) (d : Fin 3 × Bool) : ray u d 0 = u := by
  ext k; simp [ray]

theorem ray_adj (u : Site) (d : Fin 3 × Bool) (t : ℕ) :
    (linked Set.univ).Adj (ray u d t) (ray u d (t+1)) := by
  refine linked_adj.mpr ⟨Set.mem_univ _, Set.mem_univ _, d.1, ?_⟩
  rcases d with ⟨i, b⟩
  cases b
  · right
    ext k
    by_cases hk : k = i
    · subst k; simp [ray, axis]; ring
    · simp [ray, axis, hk]
  · left
    ext k
    by_cases hk : k = i
    · subst k; simp [ray, axis]; ring
    · simp [ray, axis, hk]

/-- Two different rays from the same site only meet at the site. -/
theorem ray_disjoint (hde : d ≠ e) (hs : 1 ≤ s) : ray u d s ≠ ray u e t := by
  intro h
  have h₀ (k : Fin 3) := congrFun h k
  simp only [ray, axis, add_right_inj] at h₀
  have h₁ := h₀ d.1
  rw [ite_eq_left rfl] at h₁
  by_cases hi : d.1 = e.1
  · have hb : d.2 ≠ e.2 := fun hb => hde (Prod.ext hi hb)
    rw [ite_eq_left hi] at h₁
    cases hd : d.2 <;> cases he : e.2 <;> simp_all
  · rw [ite_eq_right hi] at h₁
    cases hd : d.2 <;> simp [hd] at h₁ <;> omega

/-- Rays from the two ends of a bond do not meet when neither points at the other end. -/
theorem ray_disjoint_ends {a : Fin 3 × Bool} (hd : d ≠ a) (he : e ≠ opposite a) (s t : ℕ) :
    ray u d s ≠ ray (ray u a 1) e t := by
  intro h
  have h₀ (k : Fin 3) : (s:ℤ) * axis d k = axis a k + t * axis e k := by
    have := congrFun h k
    simp only [ray] at this
    push_cast at this
    linarith
  rcases d with ⟨i, b⟩
  rcases a with ⟨j, b'⟩
  rcases e with ⟨k, b''⟩
  have h₁ := h₀ i
  have h₂ := h₀ j
  have h₃ := h₀ k
  simp only [axis, opposite, ne_eq, Prod.mk.injEq, not_and] at h₁ h₂ h₃ hd he
  rcases eq_or_ne i j with rfl | hij
  · have hb := hd rfl
    rcases eq_or_ne k i with rfl | hki
    · have hb' := he rfl
      cases b <;> cases b' <;> cases b'' <;> simp at h₁ hb hb' <;> omega
    · simp only [hki.symm, ite_true, ite_false] at h₁
      cases b <;> cases b' <;> simp at h₁ hb
      omega
  · rcases eq_or_ne k j with rfl | hkj
    · have hb' := he rfl
      simp only [hij.symm, ite_true, ite_false] at h₂
      cases b' <;> cases b'' <;> simp at h₂ hb' <;> omega
    · simp only [hij.symm, hkj.symm, ite_true, ite_false] at h₂
      cases b' <;> simp at h₂

/-- A ray from inside a cube meets each surrounding shell, and stays in the
cube before. -/
theorem ray_shell (hu : dist u c ≤ (r:ℝ)) (hr : r < l) (d : Fin 3 × Bool) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ l + r ∧ dist (ray u d t) c = (l:ℝ) ∧
      ∀ s ≤ t, dist (ray u d s) c ≤ (l:ℝ) := by
  have h := dist_le_iff.mp hu
  obtain ⟨σ, hσ, hax⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ k, axis d k = if k = d.1 then σ else 0 := by
    refine ⟨if d.2 then 1 else -1, ?_, fun k => rfl⟩
    split
    · exact .inl rfl
    · exact .inr rfl
  let q : ℤ := σ * (u d.1 - c d.1)
  have hq : |q| ≤ r := by
    have := h d.1
    rcases hσ with rfl | rfl <;> simp only [q]
    · simpa using this
    · rw [neg_one_mul, abs_neg]; exact this
  rw [abs_le] at hq
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t:ℤ) = l - q := ⟨((l:ℤ)-q).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbound : ∀ s ≤ t, dist (ray u d s) c ≤ (l:ℝ) := fun s hs => dist_le_iff.mpr fun k => by
    have := abs_le.mp (h k)
    rw [ray, hax, abs_le]
    by_cases hk : k = d.1
    · subst hk
      rcases hσ with rfl | rfl <;> simp only [q, ite_true] at * <;> constructor <;> omega
    · simp only [hk, ite_false]
      constructor <;> omega
  refine ⟨t, by omega, by omega, le_antisymm (hbound t le_rfl) ?_, hbound⟩
  refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ d.1)
  rw [Int.dist_eq]
  have : |ray u d t d.1 - c d.1| = l := by
    rw [ray, hax]
    rcases hσ with rfl | rfl <;> simp only [q, ite_true] at *
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  exact_mod_cast this.symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
