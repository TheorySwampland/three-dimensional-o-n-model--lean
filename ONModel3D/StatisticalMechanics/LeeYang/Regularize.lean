module

public import ONModel3D.StatisticalMechanics.LeeYang.Shear

/-! Strict perturbation by a list of homogeneous shears, continuity/cone-heat.md,
lines 38–43. On any line avoiding the origin, some multiplier is nonzero.
A full block of d perturbations then leaves only simple real roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*} [Fintype ι] {d : ℕ} {P : MvPolynomial ι ℝ}
    {e x : ι → ℝ} {i : ι} {δ : ℝ} {l : List ι}

def regularize (d : ℕ) (e : ι → ℝ) (i : ι) (δ : ℝ) :
    List ι → MvPolynomial ι ℝ → MvPolynomial ι ℝ
  | [], P => P
  | j :: l, P => (shear e i j δ)^[d] (regularize d e i δ l P)

theorem regularize_nil (d : ℕ) (e : ι → ℝ) (i : ι) (δ : ℝ) (P : MvPolynomial ι ℝ) :
    regularize d e i δ [] P = P := rfl

theorem regularize_cons (d : ℕ) (e : ι → ℝ) (i j : ι) (δ : ℝ) (l : List ι)
    (P : MvPolynomial ι ℝ) :
    regularize d e i δ (j :: l) P = (shear e i j δ)^[d] (regularize d e i δ l P) := rfl

theorem regularize_homogeneous (e : ι → ℝ) (i : ι) (δ : ℝ) (l : List ι)
    (hd : 0 < d) (hP : P.IsHomogeneous d) : (regularize d e i δ l P).IsHomogeneous d := by
  induction l with
  | nil => exact hP
  | cons j l ih => exact iterate_shear_homogeneous e i j δ hd ih d

theorem regularize_zero (d : ℕ) (e : ι → ℝ) (i : ι) (l : List ι) (P : MvPolynomial ι ℝ) :
    regularize d e i 0 l P = P := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [regularize_cons, ih]
    exact Function.iterate_fixed (shear_zero e i j P) d

theorem eval_regularize (d : ℕ) (e : ι → ℝ) (i : ι) (δ : ℝ) (l : List ι)
    (P : MvPolynomial ι ℝ) : eval e (regularize d e i δ l P) = eval e P := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [regularize_cons, eval_iterate_shear_at, ih]

theorem hyperbolic_regularize (d : ℕ) (i : ι) (δ : ℝ) (l : List ι)
    (he : P.HyperbolicAt e) : (regularize d e i δ l P).HyperbolicAt e := by
  refine ⟨(eval_regularize d e i δ l P).trans_ne he.1, fun x => ?_⟩
  induction l with
  | nil => exact he.2 x
  | cons j l ih =>
    rw [regularize_cons, line_iterate_shear]
    exact splits_iterate_perturb _ ih d

theorem simple_regularize_of_mem (hd : 0 < d) (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hδ : δ ≠ 0) {j : ι} (hj : j ∈ l) (hx : eval x (skew e i j) ≠ 0) :
    (affineLineRestriction x e (regularize d e i δ l P)).roots.Nodup := by
  induction l with
  | nil => simp at hj
  | cons k l ih =>
    rw [regularize_cons, line_iterate_shear]
    by_cases hk : eval x (skew e i k) = 0
    · have hne : j ≠ k := fun h => hx (h.symm ▸ hk)
      rw [hk, mul_zero, show perturb 0 = id by funext q; simp [perturb], Function.iterate_id]
      exact ih ((List.mem_cons.mp hj).resolve_left hne)
    · exact simple_iterate_perturb (mul_ne_zero hδ hk)
        ((hyperbolic_regularize d i δ l he).2 x)
        ((regularize_homogeneous e i δ l hd hP).natDegree_affineLineRestriction_le x e)

theorem strict_regularize (hd : 0 < d) (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e)
    (hi : e i ≠ 0) (hδ : δ ≠ 0) (hl : ∀ j, j ∈ l) : Strict (regularize d e i δ l P) e := by
  refine ⟨hyperbolic_regularize d i δ l he, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := exists_skew hi hx
  exact simple_regularize_of_mem hd hP he hδ (hl j) hj

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
