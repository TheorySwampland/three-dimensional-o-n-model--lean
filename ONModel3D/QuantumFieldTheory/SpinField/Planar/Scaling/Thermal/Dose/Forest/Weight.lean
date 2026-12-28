module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Order

/-! The geometric bound for each rooted forest, `crossover/cumulant.md`
(5)–(7). The radii may depend on the full configuration. The parent-first
order is instead chosen once for each forest, before summing positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Real

variable {I : Type} [Fintype I] [DecidableEq I]
  {x : I → LatticeBond} {r : I → ℝ} {R K N : ℕ} {a d : ℝ}

def exponent (a : ℝ) (K : ℕ) : ℝ := a * (1 + 1 / (K : ℝ))

theorem exponent_pos (ha : 0 < a) (K : ℕ) : 0 < exponent a K := by
  unfold exponent
  positivity

theorem exponent_le (ha : 0 ≤ a) (K : ℕ) : a ≤ exponent a K :=
  le_mul_of_one_le_right ha (le_add_of_nonneg_right (by positivity))

/-- The full factor at a root is the geometric density factor times a
short-distance weight at the characteristic spacing. -/
theorem height_spacing (hR : 0 < R) (hd : 0 < d) (N : ℕ) :
    height R d ≤ log (size N)/3 + height (spacing R N) d := by
  have hb := size_pos N
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hl := log_nonneg (one_le_size N)
  refine max_le (add_nonneg (by positivity) (height_nonneg ..)) ?_
  refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
  rw [spacing, Real.log_div hr.ne' hd.ne', Real.log_div (by positivity) hd.ne',
    Real.log_div hr.ne' (by positivity), Real.log_rpow hb]
  exact le_of_eq (by ring)

/-- The logarithm of each tree has one link for every nonroot label
and precisely one radius mark. -/
def weight (R : ℕ) (a : ℝ) (s : Finset I) (p : ↥(sᶜ) → I)
    (x : I → LatticeBond) (r : I → ℝ) : ℝ :=
  exp (a * ((∑ i, edge R s p x i) + ∑ i ∈ s, height R (r i)))

theorem weight_bound (hr : Radius R K x r) (hR : 0 < R) (ha : 0 < a) (hK : 0 < K)
    (s : Finset I) (p : ↥(sᶜ) → I) {order : I → ℕ} (ho : Function.Injective order) :
    weight R a s p x r ≤ (size (Fintype.card I) ^ (a/3)) ^ s.card *
      ∏ i, exp (exponent a K * charge R s p order x i) := by
  let N := Fintype.card I
  let L := spacing R N
  let U := seen (2*L) order x
  let V := charge R s p order x
  have hb := size_pos N
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have h₁ := Finset.sum_le_sum (s := s) fun i _ => height_spacing hR (hr i).1 N
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h₁
  have h₂ := assign hr ho (spacing_pos hR N) (spacing_le R N) s
  have h₃ : (∑ i, edge R s p x i) + (∑ i ∈ s, U i) ≤ ∑ i, V i := by
    have he (i : I) : edge R s p x i + (if i ∈ s then U i else 0) ≤ V i := by
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi,edge,dite_eq_right (Finset.notMem_compl.mpr hi),zero_add]
        exact le_max_right ..
      rw [ite_eq_right hi,add_zero]
      exact le_max_left ..
    simpa only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  have h₄ : (∑ i, U i) ≤ ∑ i, V i := Finset.sum_le_sum fun _ _ => le_max_right ..
  have h₅ : (∑ i ∈ s, height L (r i)) ≤ ∑ i ∈ s, U i + (∑ i, V i) / K := by
    apply le_of_mul_le_mul_left _ hk
    rw [mul_add,mul_div_cancel₀ _ hk.ne']
    exact h₂.trans (add_le_add le_rfl h₄)
  have h₆ : (∑ i, edge R s p x i) + (∑ i ∈ s, height R (r i)) ≤
      s.card * (log (size N)/3) + (1+1/(K:ℝ)) * (∑ i, V i) := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    unfold L at h₅
    linarith only [h₁,h₃,h₅]
  change _ ≤ (size N ^ (a/3)) ^ s.card * ∏ i, exp (exponent a K * V i)
  rw [weight,Real.rpow_def_of_pos hb,← Real.exp_natCast_mul,← Real.exp_sum,← Finset.mul_sum,
    ← Real.exp_add, Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left h₆ ha.le).trans_eq (by unfold exponent; ring)

theorem integrate_weight (M : ℕ) (hR : 0 < R) (ha : 0 < a) (hK : 0 < K)
    (he : exponent a K < 3) (s : Finset I) (p : ↥(sᶜ) → I) (hp : p ∈ parents s)
    (r : (I → LatticeBond) → I → ℝ) (hr : ∀ x ∈ positions I M R, Radius R K x (r x)) :
    (∑ x ∈ positions I M R, weight R a s p x (r x)) ≤
      (cost M (exponent a K) * (R : ℝ)^3) ^ Fintype.card I *
        (size (Fintype.card I) ^ (a/3)) ^ s.card := by
  classical
  obtain ⟨order,ho,hp'⟩ := (Finset.mem_filter.mp hp).2
  refine (Finset.sum_le_sum fun x hx => weight_bound (hr x hx) hR ha hK s p ho).trans ?_
  rw [← Finset.mul_sum,mul_comm]
  have hb := size_pos (Fintype.card I)
  exact mul_le_mul_of_nonneg_right (integrate_order M ho hp' hR (exponent_pos ha K) he)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
