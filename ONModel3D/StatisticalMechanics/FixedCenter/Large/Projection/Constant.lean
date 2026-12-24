module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Visible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! A polynomial whose rotations all vanish is constant on the product of
spheres, center-kernel/projection.md, lines 196–200. Any two points of one
sphere are joined by at most two arcs of great circles. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MvPolynomial PhaseDiagram
open PhaseDiagram.Length (pole)
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] {N : ℕ+} {a b : Fin N}

theorem hasDerivAt_eval (p : Poly I N) {x : ℝ → I × Fin N → ℝ} {y : I × Fin N → ℝ} {t : ℝ}
    (hx : ∀ k, HasDerivAt (fun r => x r k) (y k) t) :
    HasDerivAt (fun r => eval (x r) p) (∑ k, eval (x t) (pderiv k p) * y k) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [Derivation.leibniz, map_add, map_mul, eval_X, smul_eq_mul, pderiv_X]
    refine (hp.fun_mul (hx k)).congr_deriv ?_
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.sum_eq_single k (fun l _ hl => by simp [Pi.single_eq_of_ne hl.symm])
        (fun h => (h (Finset.mem_univ k)).elim)]
      simp
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring

omit [Fintype I] in
/-- The gradient at a sphere point is radial when all rotations vanish. -/
theorem gradient_radial {p : Poly I N} {i : I} {σ : I → Spin N}
    (h : ∀ k l, k ≠ l → (σ i).val k * ev (pderiv (i, l) p) σ = (σ i).val l * ev (pderiv (i, k) p) σ)
    (k : Fin N) : ev (pderiv (i, k) p) σ =
      (∑ l, (σ i).val l * ev (pderiv (i, l) p) σ) * (σ i).val k := by
  have hs : ∑ l, (σ i).val l ^ 2 = 1 := by
    have := norm_eq_of_mem_sphere (σ i)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  calc ev (pderiv (i, k) p) σ = (∑ l, (σ i).val l ^ 2) * ev (pderiv (i, k) p) σ := by
        rw [hs, one_mul]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = k
      · subst hl
        ring
      · have := h l k hl
        linear_combination (σ i).val l * this

variable [DecidableEq I]

theorem arc_constant {p : Poly I N} {i : I}
    (h : ∀ k l, k ≠ l → ∀ σ : I → Spin N, ev (rot k l (Pi.single i 1) p) σ = 0)
    (σ : I → Spin N) (s : Spin N) (hs : (σ i).val ≠ -s.val) :
    ev p (Function.update σ i s) = ev p σ := by
  let x := (σ i).val
  let y := s.val
  have hx : ‖x‖ = 1 := norm_eq_of_mem_sphere _
  have hy : ‖y‖ = 1 := norm_eq_of_mem_sphere _
  by_cases hxy : x = y
  · rw [show s = σ i from Subtype.ext hxy.symm, Function.update_eq_self]
  let c := ⟪x, y⟫_ℝ
  let z := y - c • x
  have hxz : ⟪x, z⟫_ℝ = 0 := by
    simp [z, inner_sub_right, inner_smul_right, c, hx]
  have hz : ‖z‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx, hy, real_inner_comm x y]
    simp only [c]
    ring
  have hz0 : z ≠ 0 := by
    intro h0
    have hyc : y = c • x := sub_eq_zero.mp h0
    have hc : c ^ 2 = 1 := by
      rw [h0, norm_zero] at hz
      linarith only [hz]
    rcases mul_self_eq_one_iff.mp ((sq c).symm.trans hc) with h1 | h1
    · exact hxy (by rw [hyc, h1, one_smul])
    · exact hs (by rw [show s.val = c • x from hyc, h1, neg_one_smul, neg_neg])
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz0
  let w := r⁻¹ • z
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hxw : ⟪x, w⟫_ℝ = 0 := by rw [inner_smul_right, hxz, mul_zero]
  let v (t : ℝ) : SpinSpace N := Real.cos t • x + Real.sin t • w
  let v' (t : ℝ) : SpinSpace N := (-Real.sin t) • x + Real.cos t • w
  have hvv (t : ℝ) : ⟪v t, v t⟫_ℝ = 1 := by
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx, hw, hxw, (real_inner_comm x w).trans hxw]
    nlinarith only [Real.sin_sq_add_cos_sq t]
  have hv (t : ℝ) : ‖v t‖ = 1 := by
    have h1 := hvv t
    rw [real_inner_self_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  have hvd (t : ℝ) : ⟪v t, v' t⟫_ℝ = 0 := by
    simp only [v, v', inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hx, hw, hxw, (real_inner_comm x w).trans hxw]
    ring
  let q (t : ℝ) : Spin N := ⟨v t, mem_sphere_zero_iff_norm.mpr (hv t)⟩
  let f (t : ℝ) := ev p (Function.update σ i (q t))
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hk (k : I × Fin N) : HasDerivAt (fun r => (Function.update σ i (q r) k.1).val k.2)
        (if k.1 = i then v' t k.2 else 0) t := by
      by_cases hi : k.1 = i
      · simp only [hi, Function.update_self, ite_true, q, v, v', PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        exact ((Real.hasDerivAt_cos t).mul_const _).fun_add ((Real.hasDerivAt_sin t).mul_const _)
      · simp only [Function.update_of_ne hi, hi, ite_false]
        exact hasDerivAt_const t _
    refine (hasDerivAt_eval p hk).congr_deriv ?_
    let τ := Function.update σ i (q t)
    have hτ : (τ i).val = v t := by simp [τ, q]
    have hg := gradient_radial (p := p) (i := i) (σ := τ) fun k l hkl => by
      have := h k l hkl τ
      rw [rot_single hkl, ev_sub, ev_mul, ev_mul, ev_X, ev_X] at this
      linarith only [this]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [ite_true]
      have he (l : Fin N) : eval (fun k => (Function.update σ i (q t) k.1).val k.2)
          (pderiv (i, l) p) = _ := hg l
      simp only [he, hτ, mul_assoc, ← Finset.mul_sum]
      have hin : ∑ l, v t l * v' t l = 0 := by
        rw [← hvd t, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [hin, mul_zero]
    · intro i' _ hi
      simp [hi]
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
  have h0 : q 0 = σ i := Subtype.ext (by simp [q, v, x])
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    have := abs_real_inner_le_norm x y
    rw [hx, hy, mul_one] at this
    exact abs_le.mp this
  have h1 : q (Real.arccos c) = s := by
    refine Subtype.ext ?_
    have hr2 : Real.sin (Real.arccos c) = r := by
      rw [Real.sin_arccos, ← hz, Real.sqrt_sq hr.le]
    change Real.cos (Real.arccos c) • x + Real.sin (Real.arccos c) • w = y
    rw [Real.cos_arccos hc1.1 hc1.2, hr2, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      add_sub_cancel]
  have := hc (Real.arccos c) 0
  simp only [f, h0, h1, Function.update_eq_self] at this
  exact this

theorem update_constant (hab : a ≠ b) {p : Poly I N} {i : I}
    (h : ∀ k l, k ≠ l → ∀ σ : I → Spin N, ev (rot k l (Pi.single i 1) p) σ = 0)
    (σ : I → Spin N) (s : Spin N) : ev p (Function.update σ i s) = ev p σ := by
  by_cases hs : (σ i).val = -s.val
  · have hp (k : Fin N) : ‖(pole k : SpinSpace N)‖ = 1 := by simp [pole]
    have hk : ∃ k : Fin N, (σ i).val ≠ -pole k ∧ (pole k : SpinSpace N) ≠ -s.val := by
      have hm : s.val = -(σ i).val := by rw [hs, neg_neg]
      rw [hm, neg_neg]
      by_cases h1 : (σ i).val b = 0
      · refine ⟨b, fun he => ?_, fun he => ?_⟩
        · rw [he] at h1
          simp [pole] at h1
        · rw [← he] at h1
          simp [pole] at h1
      · refine ⟨a, fun he => h1 ?_, fun he => h1 ?_⟩
        · rw [he]
          simp [pole, hab.symm]
        · rw [← he]
          simp [pole, hab.symm]
    obtain ⟨k, h1, h2⟩ := hk
    let t : Spin N := ⟨pole k, mem_sphere_zero_iff_norm.mpr (hp k)⟩
    have h3 := arc_constant h (Function.update σ i t) s (by simpa [t] using h2)
    rw [Function.update_idem] at h3
    exact h3.trans (arc_constant h σ t h1)
  · exact arc_constant h σ s hs

theorem ev_constant (hab : a ≠ b) {p : Poly I N}
    (h : ∀ i k l, k ≠ l → ∀ σ : I → Spin N, ev (rot k l (Pi.single i 1) p) σ = 0)
    (σ τ : I → Spin N) : ev p σ = ev p τ := by
  have hs (s : Finset I) : ev p (fun i => if i ∈ s then τ i else σ i) = ev p σ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [← ih, ← update_constant hab (h i) (fun i => if i ∈ s then τ i else σ i) (τ i)]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
  have := hs Finset.univ
  simpa using this.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
