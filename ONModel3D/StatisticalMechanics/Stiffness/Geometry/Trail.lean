module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lattice paths which leave a site inside a cone around a coordinate direction.
A length and two slopes determine the path, and the transverse position at
distance j is the integer part of j times the slope, continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {u z : Site} {i : Fin 3} {b : Bool} {n j m p q α : ℕ} {ω : ℕ × ℕ × ℕ}

/-- The site at a given distance along a signed axis with two transverse positions. -/
def spot (u : Site) (i : Fin 3) (b : Bool) (m p q : ℕ) : Site := fun k =>
  u k + if k = i then (if b then (m:ℤ) else -m) else if k = i+1 then (p:ℤ) else q

private theorem ne_facts : ∀ i : Fin 3, i+1 ≠ i ∧ i+2 ≠ i ∧ i+2 ≠ i+1 ∧
    ∀ k, k = i ∨ k = i+1 ∨ k = i+2 := by decide

theorem spot_inj {m' p' q' : ℕ} (h : spot u i b m p q = spot u i b m' p' q') :
    m = m' ∧ p = p' ∧ q = q' := by
  obtain ⟨h₁, h₂, h₃, _⟩ := ne_facts i
  have e₀ := congrFun h i
  have e₁ := congrFun h (i+1)
  have e₂ := congrFun h (i+2)
  simp only [spot, h₁, h₂, h₃, ite_true, ite_false] at e₀ e₁ e₂
  refine ⟨?_, by omega, by omega⟩
  cases b <;> simp at e₀ <;> exact e₀

theorem spot_zero : spot u i b 0 0 0 = u := by
  ext k
  simp [spot]

theorem spot_dist (hp : p ≤ m) (hq : q ≤ m) : dist (spot u i b m p q) u = (m:ℝ) := by
  apply le_antisymm
  · refine dist_le_iff.mpr fun k => ?_
    simp only [spot, add_sub_cancel_left]
    split
    · cases b <;> simp
    · split <;> rw [abs_of_nonneg (by positivity)] <;> exact_mod_cast ‹_›
  · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ i)
    rw [Int.dist_eq]
    cases b <;> simp [spot]

theorem spot_step (u : Site) (i : Fin 3) (b : Bool) (m p q : ℕ) :
    ∃ k : Fin 3, spot u i b (m+1) p q = spot u i b m p q + Pi.single k 1 ∨
      spot u i b m p q = spot u i b (m+1) p q + Pi.single k 1 := by
  refine ⟨i, ?_⟩
  cases b
  · right
    ext k
    by_cases hk : k = i
    · subst k; simp [spot]; ring
    · simp [spot, hk]
  · left
    ext k
    by_cases hk : k = i
    · subst k; simp [spot]; ring
    · simp [spot, hk]

theorem spot_first (u : Site) (i : Fin 3) (b : Bool) (m p q : ℕ) :
    spot u i b m (p+1) q = spot u i b m p q + Pi.single (i+1) 1 := by
  obtain ⟨h₁, h₂, h₃, h⟩ := ne_facts i
  ext k
  rcases h k with rfl | rfl | rfl
  · simp [spot, h₁.symm]
  · simp [spot, h₁]; ring
  · simp [spot, h₂, h₃]

theorem spot_second (u : Site) (i : Fin 3) (b : Bool) (m p q : ℕ) :
    spot u i b m p (q+1) = spot u i b m p q + Pi.single (i+2) 1 := by
  obtain ⟨h₁, h₂, h₃, h⟩ := ne_facts i
  ext k
  rcases h k with rfl | rfl | rfl
  · simp [spot, h₂.symm]
  · simp [spot, h₁, h₃.symm]
  · simp [spot, h₂, h₃]; ring

/-- The transverse position at distance `j` for the slope `α/(4n)`. -/
def drift (n j α : ℕ) : ℕ := j * α / (4*n)

theorem drift_zero (n α : ℕ) : drift n 0 α = 0 := by simp [drift]

theorem drift_le (hn : 0 < n) (hα : α ≤ n) (j : ℕ) : 4 * drift n j α ≤ j := by
  have h : drift n j α * (4*n) ≤ j * α := Nat.div_mul_le_self _ _
  have h' : (4 * drift n j α) * n ≤ j * n := by nlinarith
  exact Nat.le_of_mul_le_mul_right h' hn

theorem drift_succ (hn : 0 < n) (hα : α ≤ n) (j : ℕ) :
    drift n (j+1) α = drift n j α ∨ drift n (j+1) α = drift n j α + 1 := by
  have h₁ : drift n j α ≤ drift n (j+1) α := Nat.div_le_div_right (by nlinarith)
  have h₂ : drift n (j+1) α ≤ drift n j α + 1 := by
    rw [drift, drift, ← Nat.add_div_right _ (by omega : 0 < 4*n)]
    exact Nat.div_le_div_right (by nlinarith)
  omega

/-- The sites of the path with length `ω.1` and slopes `ω.2.1`, `ω.2.2`. -/
def trail (u : Site) (i : Fin 3) (b : Bool) (n : ℕ) (ω : ℕ × ℕ × ℕ) : Finset Site :=
  ((Finset.range (ω.1+1)).image fun j => spot u i b j (drift n j ω.2.1) (drift n j ω.2.2)) ∪
  (((Finset.range ω.1).image fun j => spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2)) ∪
  ((Finset.range ω.1).image fun j => spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2)))

/-- The last site of the path. -/
def tip (u : Site) (i : Fin 3) (b : Bool) (n : ℕ) (ω : ℕ × ℕ × ℕ) : Site :=
  spot u i b ω.1 (drift n ω.1 ω.2.1) (drift n ω.1 ω.2.2)

theorem mem_trail : z ∈ trail u i b n ω ↔
    (∃ j ≤ ω.1, z = spot u i b j (drift n j ω.2.1) (drift n j ω.2.2)) ∨
    (∃ j < ω.1, z = spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2)) ∨
    (∃ j < ω.1, z = spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2)) := by
  simp only [trail, Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
    eq_comm (a := z)]

theorem start_mem : u ∈ trail u i b n ω :=
  mem_trail.mpr (.inl ⟨0, Nat.zero_le _, by rw [drift_zero, drift_zero, spot_zero]⟩)

theorem tip_mem : tip u i b n ω ∈ trail u i b n ω := mem_trail.mpr (.inl ⟨ω.1, le_rfl, rfl⟩)

theorem trail_card : (trail u i b n ω).card ≤ 3*ω.1+1 := by
  have h₁ := Finset.card_image_le (s := Finset.range (ω.1+1))
    (f := fun j => spot u i b j (drift n j ω.2.1) (drift n j ω.2.2))
  have h₂ := Finset.card_image_le (s := Finset.range ω.1)
    (f := fun j => spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2))
  have h₃ := Finset.card_image_le (s := Finset.range ω.1)
    (f := fun j => spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2))
  have h₄ := Finset.card_union_le ((Finset.range (ω.1+1)).image fun j =>
    spot u i b j (drift n j ω.2.1) (drift n j ω.2.2))
    (((Finset.range ω.1).image fun j => spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2)) ∪
    ((Finset.range ω.1).image fun j => spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2)))
  have h₅ := Finset.card_union_le
    ((Finset.range ω.1).image fun j => spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2))
    ((Finset.range ω.1).image fun j => spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2))
  rw [Finset.card_range] at h₁ h₂ h₃
  unfold trail
  omega

/-- The path is connected. -/
theorem trail_joined (hn : 0 < n) (h₁ : ω.2.1 ≤ n) (h₂ : ω.2.2 ≤ n) :
    Joined (trail u i b n ω : Set Site) := by
  let G := linked (trail u i b n ω : Set Site)
  have hA {j : ℕ} (hj : j ≤ ω.1) :
      spot u i b j (drift n j ω.2.1) (drift n j ω.2.2) ∈ (trail u i b n ω : Set Site) :=
    mem_trail.mpr (.inl ⟨j, hj, rfl⟩)
  have hB {j : ℕ} (hj : j < ω.1) :
      spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2) ∈ (trail u i b n ω : Set Site) :=
    mem_trail.mpr (.inr (.inl ⟨j, hj, rfl⟩))
  have hC {j : ℕ} (hj : j < ω.1) :
      spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2) ∈ (trail u i b n ω : Set Site) :=
    mem_trail.mpr (.inr (.inr ⟨j, hj, rfl⟩))
  have sAB {j : ℕ} (hj : j < ω.1) : G.Reachable (spot u i b j (drift n j ω.2.1) (drift n j ω.2.2))
      (spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2)) :=
    (linked_adj.mpr ⟨hA hj.le, hB hj, spot_step u i b _ _ _⟩).reachable
  have sBC {j : ℕ} (hj : j < ω.1) :
      G.Reachable (spot u i b (j+1) (drift n j ω.2.1) (drift n j ω.2.2))
      (spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2)) := by
    have hB' := hB hj
    have hC' := hC hj
    rcases drift_succ hn h₁ j with h | h
    · rw [h]
    · rw [h, spot_first] at hC' ⊢
      exact (linked_step hB' hC').reachable
  have sCA {j : ℕ} (hj : j < ω.1) :
      G.Reachable (spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n j ω.2.2))
      (spot u i b (j+1) (drift n (j+1) ω.2.1) (drift n (j+1) ω.2.2)) := by
    have hC' := hC hj
    have hA' := hA (Nat.succ_le_of_lt hj)
    rcases drift_succ hn h₂ j with h | h
    · rw [h]
    · rw [Nat.succ_eq_add_one, h, spot_second] at hA'
      rw [h, spot_second]
      exact (linked_step hC' hA').reachable
  have hr (j : ℕ) (hj : j ≤ ω.1) :
      G.Reachable u (spot u i b j (drift n j ω.2.1) (drift n j ω.2.2)) := by
    induction j with
    | zero => rw [drift_zero, drift_zero, spot_zero]
    | succ j ih => exact (ih (by omega)).trans ((sAB hj).trans ((sBC hj).trans (sCA hj)))
  have hall : ∀ z ∈ (trail u i b n ω : Set Site), G.Reachable u z := by
    intro z hz
    rcases mem_trail.mp hz with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact hr j hj
    · exact (hr j hj.le).trans (sAB hj)
    · exact (hr j hj.le).trans ((sAB hj).trans (sBC hj))
  exact fun x hx y hy => (hall x hx).symm.trans (hall y hy)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
