module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Evaluation
import Mathlib.Tactic.LinearCombination

/-! Euler contraction of the mixed signature inequality along two directions.
This gives the curvature inequality for an affine specialization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Matrix

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {w : Poly ι} {l : List (ι → ℝ)} {d : ℕ} {x : ι → ℝ}

theorem form_hess (w : Poly ι) (a b : ι → ℝ) :
    form (hess w) a b = diff a (diff b w) ∅ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part_diff]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change hess w i j * b j = b j * hess w j i
  rw [mul_comm,(hess_symm w).apply j i]

theorem Degree.form_replicate (hw : Degree (d+2) w) (x a b : ι → ℝ) :
    form (hess (mix (List.replicate d x) w)) a b =
      (d.factorial : ℝ) * value (diff a (diff b w)) x := by
  rw [form_hess,← mix_diff,← mix_diff]
  exact ((hw.diff_of_succ b).diff_of_succ a).mix_replicate x

theorem Degree.curvature (hw : Degree (d+2) w)
    (hs : OnePositive (hess (mix (List.replicate d x) w))) (hp : 0 < value w x) (a : ι → ℝ) :
    (d+2 : ℝ) * (value w x * value (diff a (diff a w)) x) ≤
      (d+1 : ℝ) * (value (diff a w) x)^2 := by
  have hk : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hxx := hw.form_replicate x x x
  rw [(hw.diff_of_succ x).euler,hw.euler] at hxx
  push_cast at hxx
  have h := hs x (by rw [hxx]; positivity) a
  rw [hxx,hw.form_replicate,hw.form_replicate,(hw.diff_of_succ a).euler] at h
  push_cast at h
  apply (mul_le_mul_iff_right₀ (show 0 < (d.factorial : ℝ)^2 * (d+1 : ℝ) by positivity)).mp
  linear_combination h

theorem Degree.diff_twice_zero (hw : Degree d w) (hd : d < 2) (a : ι → ℝ) :
    diff a (diff a w) = 0 := by
  ext s
  by_contra h
  obtain ⟨i,hi,hi'⟩ := diff_witness h
  obtain ⟨j,hj,hj'⟩ := diff_witness hi'
  have hcard := hw _ hj'
  rw [Finset.card_insert_of_notMem hj,Finset.card_insert_of_notMem hi] at hcard
  omega

theorem Regular.ray_curvature (hw : Regular (l.length + d) w) (hl : ∀ a ∈ l, 0 ≤ a)
    (hx : 0 ≤ x) (hp : 0 < value (mix l w) x) (a : ι → ℝ) :
    value (mix l w) x * value (diff a (diff a (mix l w))) x ≤ (value (diff a (mix l w)) x)^2 := by
  have hd := hw.degree.mix_of_add
  by_cases he : d < 2
  · rw [hd.diff_twice_zero he]
    simpa [value] using sq_nonneg (value (diff a (mix l w)) x)
  obtain ⟨n,hn⟩ : ∃ n, d = n+2 := ⟨d-2,by omega⟩
  subst d
  have hs : OnePositive (hess (mix (List.replicate n x) (mix l w))) := by
    rw [← mix_append]
    apply Regular.mixed
    · rw [List.length_append,List.length_replicate,
        show n + l.length + 2 = l.length + (n+2) by omega]
      exact hw
    · exact List.forall_mem_append.mpr ⟨fun b hb => (List.eq_of_mem_replicate hb).symm ▸ hx,hl⟩
  have h := hd.curvature hs hp a
  apply (mul_le_mul_iff_right₀ (show 0 < (n+2 : ℝ) by positivity)).mp
  linear_combination h + sq_nonneg (value (diff a (mix l w)) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
