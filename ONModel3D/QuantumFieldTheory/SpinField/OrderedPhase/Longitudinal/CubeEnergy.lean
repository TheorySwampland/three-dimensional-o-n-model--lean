module

public import ONModel3D.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SegmentEnergy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The three-dimensional block energy inequality after (1) in
longitudinal-zero/block.md. For each pair of sites change the coordinates
in order. Exchanging the coordinates already changed permutes ordered
pairs and reduces the sum for each step to a line estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Function

private abbrev Cell (n : ℕ) := Fin 3 → Fin n

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

private def mix (r : ℕ) (i j : Cell n) : Cell n :=
  fun k => if k.val < r then j k else i k

private theorem mix_succ (d : Fin 3) (i j : Cell n) :
    mix (d.val + 1) i j = update (mix d.val i j) d (mix d.val j i d) := by
  funext k
  by_cases hk : k = d
  · subst k
    simp [mix]
  · have he : k.val < d.val + 1 ↔ k.val < d.val := by omega
    simp only [update_of_ne hk, mix, he]

private theorem sum_mix (r : ℕ) (A : Cell n → Cell n → ℝ) :
    (∑ z : Cell n × Cell n, A (mix r z.1 z.2) (mix r z.2 z.1)) =
      ∑ i, ∑ j, A i j := by
  let T (z : Cell n × Cell n) := (mix r z.1 z.2, mix r z.2 z.1)
  have ht : Involutive T := by
    intro z
    apply Prod.ext <;> funext k <;> by_cases hk : k.val < r <;> simp [T, mix, hk]
  exact (Equiv.sum_comp (ht.toPerm T) (fun z => A z.1 z.2)).trans (Fintype.sum_prod_type _)

private theorem sum_update (d : Fin 3) (D : Cell n → ℝ) :
    (∑ i : Cell n, ∑ k : Fin n, D (update i d k)) = (n : ℝ) * ∑ i, D i := by
  let T (z : Cell n × Fin n) := (update z.1 d z.2, z.1 d)
  have ht : Involutive T := by
    intro z
    simp [T, update_idem]
  have he := Equiv.sum_comp (ht.toPerm T) (fun z => D z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [Involutive.coe_toPerm, T, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] using he

private theorem path_sq_le (G : Cell n → E) (i j : Cell n) :
    ‖G i - G j‖^2 ≤ 3 * ∑ d : Fin 3, ‖G (mix d.val i j) - G (mix (d.val+1) i j)‖^2 := by
  let g r := G (mix r i j)
  have he : (∑ d : Fin 3, (g (d.val+1) - g d.val)) = G j - G i := by
    have hz : mix 0 i j = i := by ext k; simp [mix]
    have ht : mix 3 i j = j := by ext k; simp [mix, k.isLt]
    rw [Fin.sum_univ_eq_sum_range (fun r => g (r+1) - g r) 3, Finset.sum_range_sub]
    simp only [g, hz, ht]
  rw [norm_sub_rev, ← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact le_of_eq (congrArg (fun t : ℝ => 3 * t)
    (Finset.sum_congr rfl fun _ _ => congrArg (fun t : ℝ => t^2) (norm_sub_rev _ _)))

private def cubePoint (a : Site) (i : Cell n) : Site :=
  a + fun d => ((i d).val : ℤ)

private def linePoint (a : Site) (i : Cell n) (d : Fin 3) (k : ℕ) : Site :=
  update (cubePoint a i) d (a d + (k : ℤ))

private theorem linePoint_val (a : Site) (i : Cell n) (d : Fin 3) (k : Fin n) :
    linePoint a i d k.val = cubePoint a (update i d k) := by
  funext j
  by_cases hj : j = d
  · subst j
    simp [linePoint, cubePoint]
  · simp [linePoint, cubePoint, hj]

private theorem linePoint_succ (a : Site) (i : Cell n) (d : Fin 3) (k : ℕ) :
    linePoint a i d (k+1) = linePoint a i d k + Pi.single d 1 := by
  funext j
  by_cases hj : j = d
  · subst j
    simp [linePoint, add_assoc]
  · simp [linePoint, hj]

private theorem line_sq_le (a : Site) (F : Site → E) (d : Fin 3) (i j : Cell n) :
    ‖F (cubePoint a i) - F (cubePoint a (update i d (j d)))‖^2 ≤
      (n : ℝ) * ∑ k : Fin n, ‖F (cubePoint a (update i d k) + Pi.single d 1) -
        F (cubePoint a (update i d k))‖^2 := by
  have h := segment_norm_sq_le (fun k => F (linePoint a i d k)) n (i d).isLt (j d).isLt
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [linePoint_succ, linePoint_val, update_eq_self] using h

private theorem direction_energy_le (n : ℕ) (a : Site) (F : Site → E) (d : Fin 3) :
    (∑ z : Cell n × Cell n, ‖F (cubePoint a (mix d.val z.1 z.2)) -
      F (cubePoint a (mix (d.val+1) z.1 z.2))‖^2) ≤
    (Fintype.card (Cell n) : ℝ) * ((n : ℝ)^2 *
      ∑ i : Cell n, ‖F (cubePoint a i + Pi.single d 1) - F (cubePoint a i)‖^2) := by
  let D (i : Cell n) := ‖F (cubePoint a i + Pi.single d 1) - F (cubePoint a i)‖^2
  let A (i j : Cell n) := ‖F (cubePoint a i) - F (cubePoint a (update i d (j d)))‖^2
  simp_rw [mix_succ]
  rw [sum_mix d.val A]
  calc
    _ ≤ ∑ i : Cell n, ∑ _j : Cell n, (n : ℝ) * ∑ k : Fin n, D (update i d k) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => line_sq_le a F d i j
    _ = (Fintype.card (Cell n) : ℝ) * ((n : ℝ)^2 * ∑ i, D i) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [sum_update d D]
      ring

theorem cube_energy_le [NormedSpace ℝ E] (n : ℕ) (hn : 0 < n) (a : Site) (F : Site → E) :
    let x (i : Fin 3 → Fin n) : Site := a + fun k => ((i k).val : ℤ)
    let G i := F (x i)
    (∑ i, ‖G i - (Fintype.card (Fin 3 → Fin n) : ℝ)⁻¹ • ∑ k, G k‖^2) ≤
      3 * (n : ℝ)^2 * ∑ d : Fin 3, ∑ i, ‖F (x i + Pi.single d 1) - F (x i)‖^2 := by
  let : NeZero n := ⟨hn.ne'⟩
  let G (i : Cell n) := F (cubePoint a i)
  have hc : (Fintype.card (Cell n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  refine (sum_sq_sub_average_le G).trans ?_
  have hp : (∑ i, ∑ j, ‖G i - G j‖^2) ≤
      3 * ∑ d : Fin 3, (Fintype.card (Cell n) : ℝ) * ((n : ℝ)^2 *
        ∑ i : Cell n, ‖F (cubePoint a i + Pi.single d 1) - F (cubePoint a i)‖^2) := by
    calc
      _ = ∑ z : Cell n × Cell n, ‖G z.1 - G z.2‖^2 := (Fintype.sum_prod_type _).symm
      _ ≤ ∑ z : Cell n × Cell n, 3 * ∑ d : Fin 3,
          ‖G (mix d.val z.1 z.2) - G (mix (d.val+1) z.1 z.2)‖^2 :=
        Finset.sum_le_sum fun z _ => path_sq_le G z.1 z.2
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun d _ => direction_energy_le n a F d) (by norm_num)
  refine (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
