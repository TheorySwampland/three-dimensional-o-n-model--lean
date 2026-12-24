module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Window
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The change of a function along a ray, when all bonds used have a conductance
at least θ. A ray from a point near a site meets every larger sphere around it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β θ δ : ℝ} {x y u : Site → ℝ} {i p v w z : Site} {n l r k : ℕ} {d : Fin 3 × Bool}

theorem conduct_symm (β : ℝ) (x y : Site → ℝ) (v w : Site) :
    conduct β x y v w = conduct β x y w v := by
  rw [conduct, conduct, add_comm]

/-- The lattice bond of a step. -/
def bondOf (v : Site) (d : Fin 3 × Bool) : LatticeBond := if d.2 then (v, d.1) else (v + step d, d.1)

theorem bondOf_ends (v : Site) (d : Fin 3 × Bool) :
    ((bondOf v d).1 = v ∧ target (bondOf v d) = v + step d) ∨
      ((bondOf v d).1 = v + step d ∧ target (bondOf v d) = v) := by
  rcases d with ⟨j, b⟩
  cases b
  · refine .inr ⟨rfl, ?_⟩
    simp [bondOf, target, step]
  · exact .inl ⟨rfl, rfl⟩

theorem bondOf_mem {Q : Finset Site} (hv : v ∈ Q) (hw : v + step d ∈ Q) :
    bondOf v d ∈ bondsIn Q := by
  rcases bondOf_ends v d with h | h
  · exact mem_bondsIn.mpr ⟨by rwa [h.1], by rwa [h.2]⟩
  · exact mem_bondsIn.mpr ⟨by rwa [h.1], by rwa [h.2]⟩

/-- One bond of the window in the energy. -/
theorem bond_energy
    (hc : ∀ e ∈ bondsIn (move i (box (reach n))), 0 ≤ conduct β x y e.1 (target e))
    (hv : v ∈ move i (box (reach n))) (hw : v + step d ∈ move i (box (reach n))) (u : Site → ℝ) :
    conduct β x y v (v + step d) * (u (v + step d) - u v) ^ 2 ≤ energyNear β x y n i u := by
  have h1 := Finset.single_le_sum (f := fun e : LatticeBond =>
    conduct β x y e.1 (target e) * (u (target e) - u e.1) ^ 2)
    (fun e he => mul_nonneg (hc e he) (sq_nonneg _)) (bondOf_mem hv hw)
  refine le_trans (le_of_eq ?_) h1
  rcases bondOf_ends v d with h3 | h3
  · rw [h3.1, h3.2]
  · rw [h3.1, h3.2, conduct_symm]
    ring

/-- One bond of conductance at least θ. -/
theorem bond_change (hθ : 0 < θ)
    (hc : ∀ e ∈ bondsIn (move i (box (reach n))), 0 ≤ conduct β x y e.1 (target e))
    (hv : v ∈ move i (box (reach n))) (hw : v + step d ∈ move i (box (reach n)))
    (h : θ ≤ conduct β x y v (v + step d)) (u : Site → ℝ) :
    |u (v + step d) - u v| ≤ Real.sqrt (energyNear β x y n i u / θ) := by
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ hθ, mul_comm]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (bond_energy hc hv hw u)

/-- A function which changes at most by δ at every step of a ray. -/
theorem along_change (h : ∀ k < n, |u (p + (k + 1) • step d) - u (p + k • step d)| ≤ δ)
    (hk : k ≤ n) : |u (p + k • step d) - u p| ≤ k * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := h k (by omega)
    have h2 := ih (by omega)
    have h3 := abs_add_le (u (p + (k + 1) • step d) - u (p + k • step d)) (u (p + k • step d) - u p)
    rw [sub_add_sub_cancel] at h3
    push_cast
    linarith only [h1, h2, h3]

/-- A ray from a point near i meets every larger sphere. -/
theorem ray_sphere (hp : p ∈ move i (box r)) (hr : r ≤ l) (d : Fin 3 × Bool) :
    ∃ k ≤ l + r, p + k • step d ∈ sphere i l := by
  have h1 := mem_window.mp hp
  have h2 := abs_le.mp (h1 d.1)
  have hw : way d.2 = 1 ∨ way d.2 = -1 := by cases d.2 <;> simp [way]
  have hr' : (r:ℤ) ≤ l := by exact_mod_cast hr
  have h3 : 0 ≤ (l:ℤ) - way d.2 * (p d.1 - i d.1) := by
    rcases hw with h | h <;> rw [h] <;> linarith only [h2.1, h2.2, hr']
  have h4 : (l:ℤ) - way d.2 * (p d.1 - i d.1) ≤ l + r := by
    rcases hw with h | h <;> rw [h] <;> linarith only [h2.1, h2.2, hr']
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h3
  have hd : (p + k • step d) d.1 - i d.1 = way d.2 * l := by
    rw [along_apply, ite_eq_left rfl]
    rcases hw with h | h <;> rw [h] at hk ⊢ <;> linarith only [hk]
  refine ⟨k, by exact_mod_cast hk ▸ h4, mem_sphere.mpr ⟨fun j => ?_, d.1, ?_⟩⟩
  · by_cases hj : j = d.1
    · subst hj
      rw [hd, abs_mul, abs_way, one_mul, Nat.abs_cast]
    · rw [along_apply, ite_eq_right hj, add_zero]
      exact (h1 j).trans hr'
  · rw [hd, abs_mul, abs_way, one_mul, Nat.abs_cast]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
