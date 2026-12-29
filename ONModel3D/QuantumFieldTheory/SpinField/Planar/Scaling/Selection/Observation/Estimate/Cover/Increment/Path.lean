module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Site
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Path

/-! Move finitely many marked lattice points along coordinate edges.
Both endpoints of every edge stay inside the prescribed product of
cubes, even when the edge is traversed backwards. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical Finset
open Stress.Fixed.Construction

variable {n : ℕ}

theorem path (F : (Fin n → Site) → ℝ) (x v : Fin n → Site) (r : ℕ) {B : ℝ}
    (hb : 0 ≤ B) (hv : ∀ i, v i ∈ box r)
    (hf : ∀ w : Fin n → Site, (∀ i, w i ∈ box r) → ∀ i j,
      |F (x+w+Estimate.step i j 1) - F (x+w)| ≤ B) :
    |F (x+v)-F x| ≤ n*3*(r:ℝ)*B := by
  let length (u : Fin n → Site) := ∑ i, Displacement.steps (u i)
  have aux (u : Fin n → Site) (hu : ∀ i, u i ∈ box r) :
      |F (x+u)-F x| ≤ (length u:ℝ)*B := by
    induction u using WellFounded.induction (measure length).wf with
    | h u ih =>
      by_cases h0 : u = 0
      · rw [h0, add_zero, sub_self, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hb
      obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra! h
        exact h0 (funext h)
      obtain ⟨z,hz,he,j,hj⟩ := Displacement.before (hu i) hi
      let w := Function.update u i z
      have hw (k) : w k ∈ box r := by
        by_cases hk : k = i
        · simpa [hk,w] using hz
        simpa [w,hk] using hu k
      have hlen : length w + 1 = length u := by
        have hsum : ∑ k ∈ univ.erase i, Displacement.steps (w k) =
            ∑ k ∈ univ.erase i, Displacement.steps (u k) := by
          refine sum_congr rfl fun k hk => ?_
          simp [w,(mem_erase.mp hk).1]
        unfold length
        rw [← sum_erase_add _ _ (mem_univ i), hsum, add_assoc,
          ← sum_erase_add _ (fun k => Displacement.steps (u k)) (mem_univ i)]
        simpa only [w,Function.update_self] using
          congrArg ((∑ k ∈ univ.erase i, Displacement.steps (u k)) + ·) he
      have hs : |F (x+u)-F (x+w)| ≤ B := by
        rcases hj with hj | hj
        · have ht : w + Estimate.step i j 1 = u := by
            funext k
            by_cases hk : k = i
            · simpa [hk,w,Estimate.step,Displacement.step] using hj
            simp [w,Estimate.step,hk]
          simpa only [add_assoc,ht] using hf w hw i j
        have ht : u + Estimate.step i j 1 = w := by
          funext k
          by_cases hk : k = i
          · simpa [hk,w,Estimate.step,Displacement.step] using hj
          simp [w,Estimate.step,hk]
        rw [abs_sub_comm]
        simpa only [add_assoc,ht] using hf u hu i j
      have hlt : length w < length u := by omega
      rw [← hlen,Nat.cast_succ,add_mul,one_mul,add_comm _ B]
      exact (abs_sub_le _ _ _).trans (add_le_add hs (ih w hlt hw))
  have hl : length v ≤ n*(3*r) := by
    simpa [length] using sum_le_sum (s := univ) fun i _ => Displacement.steps_le (hv i)
  rw [← mul_assoc] at hl
  exact (aux _ hv).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
