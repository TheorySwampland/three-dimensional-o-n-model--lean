module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
import Mathlib.Analysis.Normed.Module.Normalize

/-! Normalize lines away from the origin on a fixed coordinate section.
The compact parameter set for strict hyperbolicity is the unit sphere
in this section, continuity/cone-heat.md, lines 28–37. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

theorem simple_affine {p : ℝ[X]} (hs : p.Splits) (hn : p.roots.Nodup)
    {a c : ℝ} (ha : a ≠ 0) (b : ℝ) (hc : c ≠ 0) :
    let q := C c * p.comp (C a * X + C b)
    q.Splits ∧ q.roots.Nodup := by
  intro q
  have hd : (C a * X + C b).natDegree ≤ 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X _ ha]
  refine ⟨(hs.comp_of_natDegree_le_one hd).C_mul c, ?_⟩
  unfold q
  rw [roots_C_mul _ hc]
  apply Multiset.Nodup.of_map (fun t => a * t + b)
  rw [map_roots_comp_C_mul_X_add_C p a b (isUnit_iff_ne_zero.mpr ha)]
  exact hn

open MvPolynomial (affineLineRestriction)

variable {ι : Type*} {d : ℕ} {P : MvPolynomial ι ℝ} {e : ι → ℝ}

theorem line_parallel (hP : P.IsHomogeneous d) (e : ι → ℝ) (r : ℝ) :
    affineLineRestriction (r • e) e P = (X + C r)^d * C (MvPolynomial.eval e P) := by
  apply Polynomial.funext
  intro t
  rw [line_eval, ← add_smul, hP.eval_smul, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    eval_C, add_comm r t]

theorem line_affine (hP : P.IsHomogeneous d) (y e : ι → ℝ) {a : ℝ} (ha : a ≠ 0) (r : ℝ) :
    affineLineRestriction (a • y + r • e) e P =
      C (a^d) * (affineLineRestriction y e P).comp (C a⁻¹ * X + C (a⁻¹ * r)) := by
  apply Polynomial.funext
  intro t
  rw [line_eval, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C,
    line_eval, ← hP.eval_smul, smul_add, smul_smul, ← mul_add, mul_inv_cancel_left₀ ha,
    add_assoc, ← add_smul, add_comm r t]

theorem strict_of_unit [Fintype ι] {i : ι} (hP : P.IsHomogeneous d)
    (he : MvPolynomial.eval e P ≠ 0) (hi : e i ≠ 0)
    (hs : ∀ x : ι → ℝ, x i = 0 → ‖x‖ = 1 →
      (affineLineRestriction x e P).Splits ∧ (affineLineRestriction x e P).roots.Nodup) :
    Strict P e := by
  have aux (x : ι → ℝ) (hx : ∀ r : ℝ, x ≠ r • e) :
      (affineLineRestriction x e P).Splits ∧ (affineLineRestriction x e P).roots.Nodup := by
    let r := x i / e i
    let v := x - r • e
    have hv : v ≠ 0 := sub_ne_zero.mpr (hx r)
    have hvi : v i = 0 := by
      simp only [v, r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self]
    have hu : NormedSpace.normalize v i = 0 := by
      simp [NormedSpace.normalize, hvi]
    obtain ⟨h₁,h₂⟩ := hs _ hu (NormedSpace.norm_normalize hv)
    have hnorm := (norm_pos_iff.mpr hv).ne'
    have hline := line_affine hP (NormedSpace.normalize v) e hnorm r
    rw [NormedSpace.norm_smul_normalize, show v + r • e = x from sub_add_cancel _ _] at hline
    rw [hline]
    exact simple_affine h₁ h₂ (inv_ne_zero hnorm) _ (pow_ne_zero d hnorm)
  refine ⟨⟨he,fun x => ?_⟩, fun x hx => (aux x hx).2⟩
  by_cases hx : ∀ r : ℝ, x ≠ r • e
  · exact (aux x hx).1
  · obtain ⟨r,hr⟩ := not_forall.mp hx
    rw [not_ne_iff.mp hr, line_parallel hP]
    exact ((Splits.X_add_C _).pow _).mul (Splits.C _)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
