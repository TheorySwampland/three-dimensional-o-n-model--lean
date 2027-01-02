module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Center
import Mathlib.Tactic.Ring

/-! Open the exterior from the farthest site inwards. The observation, the positive base table and the local factors stay fixed along the entire chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset
open scoped Classical

variable {I Ω : Type} [Fintype Ω] {a : I → Ω → ℝ} {p q : Ω → ℝ} {E : Finset I}

def Beyond (d : I → ℝ) (E : Finset I) (i : I) (U : Finset I) : Prop :=
  U ⊆ E ∧ i ∉ U ∧ ∀ j ∈ U, d i ≤ d j

theorem sweep (a : I → Ω → ℝ) (p q : Ω → ℝ) (d : I → ℝ)
    (h : ∀ X, 0 < read a p X) (E : Finset I) :
    ∃ L : I → Finset I, (∀ i ∈ E, Beyond d E i (L i)) ∧
      ratio a p q E - ratio a p q ∅ =
        ∑ i ∈ E, response a p q i (L i) * (read a p (L i) / read a p (insert i (L i))) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : E.Nonempty
    · obtain ⟨i,hi,hmin⟩ := E.exists_min_image d he
      obtain ⟨L,hL,hs⟩ := ih (E.erase i) (erase_ssubset hi)
      let M := Function.update L i (E.erase i)
      have hm : M i = E.erase i := Function.update_self ..
      have hn (j) (hj : j ∈ E.erase i) : M j = L j :=
        Function.update_of_ne (mem_erase.mp hj).1 _ _
      refine ⟨M,?_,?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          rw [hm]
          exact ⟨erase_subset _ _,notMem_erase _ _,fun y hy => hmin y (mem_erase.mp hy).2⟩
        have hj' : j ∈ E.erase i := mem_erase.mpr ⟨hji,hj⟩
        rw [hn _ hj']
        exact ⟨(hL j hj').1.trans (erase_subset ..),(hL j hj').2⟩
      have ht := step a p q (notMem_erase i E) (h _) (h _)
      rw [insert_erase hi] at ht
      rw [← add_sum_erase _ _ hi,hm,insert_erase hi,← ht,
        show ratio a p q E - ratio a p q ∅ = ratio a p q E - ratio a p q (E.erase i) +
          (ratio a p q (E.erase i) - ratio a p q ∅) by ring,hs]
      exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [hn j hj])
    rw [not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ => ∅,by simp⟩

theorem sweep_bound (ha : ∀ i x, 1/2 ≤ a i x) (hp : ∀ x, 0 ≤ p x)
    (h : ∀ X, 0 < read a p X) (d : I → ℝ) {B : I → ℝ}
    (hb : ∀ i ∈ E, ∀ U, Beyond d E i U → |response a p q i U| ≤ B i) :
    |ratio a p q E - ratio a p q ∅| ≤ 2 * ∑ i ∈ E, B i := by
  obtain ⟨L,hL,hs⟩ := sweep a p q d h E
  rw [hs,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_of_pos (div_pos (h _) (h _)),mul_comm]
  exact mul_le_mul (mass_ratio ha hp (hL i hi).2.1 (h _))
    (hb i hi _ (hL i hi)) (abs_nonneg _) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
