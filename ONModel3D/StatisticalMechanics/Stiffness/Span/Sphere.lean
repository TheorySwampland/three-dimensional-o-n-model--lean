module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Path
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Any two points of a sphere in the maximum norm are joined by bonds inside
the sphere, by three segments from each point to a corner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {δ : ℝ} {u : Site → ℝ} {i w z : Site} {l : ℕ}

/-- One segment in a sphere, in a direction other than that of a touched face. -/
theorem segment_change (h : ∀ e ∈ bondsIn (sphere i l), |u (target e) - u e.1| ≤ δ)
    (h0 : 0 ≤ δ) (hz : z ∈ sphere i l) {j j' : Fin 3} (hj : j' ≠ j) (hj' : |z j' - i j'| = l) :
    Function.update z j (i j + l) ∈ sphere i l ∧
      |u (Function.update z j (i j + l)) - u z| ≤ 2 * l * δ := by
  have hz' := (mem_sphere.mp hz).1
  have hzj := abs_le.mp (hz' j)
  have hw (t : ℕ) (ht : z j + t ≤ i j + l) : Function.update z j (z j + t) ∈ sphere i l := by
    refine mem_sphere.mpr ⟨fun m => ?_, j', by rwa [Function.update_of_ne hj]⟩
    by_cases hm : m = j
    · subst hm
      rw [Function.update_self, abs_le]
      constructor <;> linarith only [hzj.1, ht, Int.natCast_nonneg t]
    · rw [Function.update_of_ne hm]
      exact hz' m
  have hs (t : ℕ) (ht : z j + t ≤ i j + l) :
      |u (Function.update z j (z j + t)) - u z| ≤ t * δ := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht' : z j + t ≤ i j + l := by push_cast at ht; linarith only [ht]
      have e1 : target (Function.update z j (z j + t), j) =
          Function.update z j (z j + (t + 1 : ℕ)) := by
        funext m
        by_cases hm : m = j
        · subst hm
          simp [target, add_assoc]
        · simp [target, hm]
      have h1 := h (Function.update z j (z j + t), j) (mem_bondsIn.mpr ⟨hw t ht', e1 ▸ hw _ ht⟩)
      rw [e1] at h1
      have h2 := ih ht'
      have h3 := abs_add_le (u (Function.update z j (z j + (t + 1 : ℕ))) -
        u (Function.update z j (z j + t))) (u (Function.update z j (z j + t)) - u z)
      rw [sub_add_sub_cancel] at h3
      push_cast at h1 h3 ⊢
      linarith only [h1, h2, h3]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, z j + t = i j + l :=
    ⟨(i j + l - z j).toNat, by rw [Int.toNat_of_nonneg (by linarith only [hzj.2])]; ring⟩
  have ht2 : (t:ℝ) ≤ 2 * l := by
    have : (t:ℤ) ≤ 2 * l := by linarith only [ht, hzj.1]
    exact_mod_cast this
  rw [← ht]
  exact ⟨hw t ht.le, (hs t ht.le).trans (mul_le_mul_of_nonneg_right ht2 h0)⟩

/-- Any two points of a sphere. -/
theorem sphere_change (h : ∀ e ∈ bondsIn (sphere i l), |u (target e) - u e.1| ≤ δ)
    (h0 : 0 ≤ δ) (hz : z ∈ sphere i l) (hw : w ∈ sphere i l) : |u z - u w| ≤ 12 * l * δ := by
  have key {z : Site} (hz : z ∈ sphere i l) : |u (fun j => i j + l) - u z| ≤ 6 * l * δ := by
    obtain ⟨j, hj⟩ := (mem_sphere.mp hz).2
    have hn : j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j ∧ j + 1 ≠ j + 2 := by fin_cases j <;> decide
    obtain ⟨h1, h1'⟩ := segment_change h h0 hz hn.1 hj
    let z1 := Function.update z (j + 1) (i (j + 1) + l)
    have h1j : |z1 j - i j| = l := by
      change |Function.update z (j + 1) (i (j + 1) + l) j - i j| = l
      rwa [Function.update_of_ne hn.1]
    obtain ⟨h2, h2'⟩ := segment_change h h0 h1 hn.2.1 h1j
    let z2 := Function.update z1 (j + 2) (i (j + 2) + l)
    have h2j : |z2 (j + 1) - i (j + 1)| = l := by
      change |Function.update z1 (j + 2) (i (j + 2) + l) (j + 1) - i (j + 1)| = l
      rw [Function.update_of_ne hn.2.2.2]
      change |Function.update z (j + 1) (i (j + 1) + l) (j + 1) - i (j + 1)| = l
      simp
    obtain ⟨-, h3'⟩ := segment_change h h0 h2 hn.2.2.1 h2j
    have he : Function.update z2 j (i j + l) = fun m => i m + (l:ℤ) := by
      funext m
      have hm : m = j ∨ m = j + 1 ∨ m = j + 2 := by fin_cases j <;> fin_cases m <;> decide
      by_cases h4 : m = j
      · subst h4
        simp
      · rw [Function.update_of_ne h4]
        by_cases h5 : m = j + 2
        · subst h5
          simp [z2]
        · have h6 : m = j + 1 := by tauto
          subst h6
          simp [z2, z1, hn.2.2.2]
    rw [show Function.update (Function.update (Function.update z (j + 1) (i (j + 1) + l)) (j + 2)
      (i (j + 2) + l)) j (i j + l) = fun m => i m + (l:ℤ) from he] at h3'
    have h4 := abs_add_le (u (fun m => i m + (l:ℤ)) - u z2) (u z2 - u z1)
    have h5 := abs_add_le (u (fun m => i m + (l:ℤ)) - u z1) (u z1 - u z)
    rw [sub_add_sub_cancel] at h4 h5
    linarith only [h1', h2', h3', h4, h5]
  have h1 := abs_sub_le (u z) (u fun j => i j + (l:ℤ)) (u w)
  rw [abs_sub_comm (u z) (u fun j => i j + (l:ℤ))] at h1
  linarith only [h1, key hz, key hw]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
