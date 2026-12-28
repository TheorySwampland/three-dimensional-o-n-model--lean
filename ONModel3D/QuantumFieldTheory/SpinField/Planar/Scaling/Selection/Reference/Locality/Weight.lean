module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Change
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential spatial weights on arrays of local Banach spaces.
A bound on one row with the exponential of the displacement controls
all possible choices of the distinguished source cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Real Finset

variable {I J : Type*} {V : I → Type*} {W : J → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]

def weight (r : I → ℝ) : (∀ i, V i) ≃L[ℝ] (∀ i, V i) where
  toFun x i := exp (r i) • x i
  invFun y i := exp (-r i) • y i
  left_inv x := by ext i; simp [smul_smul, ← exp_add]
  right_inv y := by ext i; simp [smul_smul, ← exp_add]
  map_add' x y := by ext i; simp [smul_add]
  map_smul' c x := by ext i; simp [smul_comm c]
  continuous_toFun := continuous_pi fun i => continuous_const.smul (continuous_apply i)
  continuous_invFun := continuous_pi fun i => continuous_const.smul (continuous_apply i)

theorem norm_weight (r : I → ℝ) (x : ∀ i, V i) (i : I) :
    ‖weight r x i‖ = exp (r i) * ‖x i‖ := by
  change ‖exp (r i) • x i‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]

variable [Fintype I] [Fintype J]

theorem entry (r : I → ℝ) (x : ∀ i, V i) (i : I) :
    exp (r i) * ‖x i‖ ≤ ‖weight r x‖ :=
  (norm_weight r x i).symm.trans_le (norm_le_pi_norm _ _)

/-- A row estimate can be used on a single vector. This permits a
different bound on the kernel of the low projection. -/
theorem pointwise (r : I → ℝ) (s : J → ℝ) (y : ∀ i, V i) (v : ∀ j, W j)
    (A : J → I → ℝ) (ha : ∀ j i, 0 ≤ A j i)
    (ht : ∀ j, ‖v j‖ ≤ ∑ i, A j i * ‖y i‖)
    {C : ℝ} (hc : 0 ≤ C) (hs : ∀ j, ∑ i, A j i * exp (s j - r i) ≤ C) :
    ‖weight s v‖ ≤ C * ‖weight r y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr fun j => ?_
  rw [norm_weight]
  refine (mul_le_mul_of_nonneg_left (ht j) (exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (hs j) (norm_nonneg _)))
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (entry r y i)
    (mul_nonneg (ha j i) (exp_pos _).le))
  rw [← mul_assoc _ (exp (r i)), mul_assoc (A j i), ← exp_add, sub_add_cancel]
  exact le_of_eq (by ring)

/-- The conjugated operator may have a small norm even when the
coordinate changes themselves have very large norms. -/
theorem row (r : I → ℝ) (s : J → ℝ) (T : (∀ i, V i) →L[ℝ] (∀ j, W j))
    (A : J → I → ℝ) (ha : ∀ j i, 0 ≤ A j i)
    (ht : ∀ x j, ‖T x j‖ ≤ ∑ i, A j i * ‖x i‖)
    {C : ℝ} (hc : 0 ≤ C) (hs : ∀ j, ∑ i, A j i * exp (s j - r i) ≤ C) :
    ‖conjugate (weight r) (weight s) T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  obtain ⟨y, rfl⟩ := (weight r).surjective x
  rw [intertwine]
  exact pointwise r s y _ A ha (ht y) hc hs

omit [Fintype J] in
private theorem displacement {X : Type*} [MetricSpace X] (z : X) (x : I → X) (y : J → X)
    {τ : ℝ} (ht : 0 ≤ τ) (A : J → I → ℝ) (ha : ∀ j i, 0 ≤ A j i)
    {C : ℝ} (hs : ∀ j, ∑ i, A j i * exp (τ * dist (y j) (x i)) ≤ C) (j : J) :
    ∑ i, A j i * exp (τ * dist (y j) z - τ * dist (x i) z) ≤ C := by
  refine le_trans (sum_le_sum fun i _ => ?_) (hs j)
  apply mul_le_mul_of_nonneg_left _ (ha j i)
  rw [exp_le_exp, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [dist_triangle (y j) (x i) z]) ht

theorem spatial {X : Type*} [MetricSpace X] (z : X) (x : I → X) (y : J → X)
    {τ : ℝ} (ht : 0 ≤ τ) (T : (∀ i, V i) →L[ℝ] (∀ j, W j))
    (A : J → I → ℝ) (ha : ∀ j i, 0 ≤ A j i)
    (hm : ∀ v j, ‖T v j‖ ≤ ∑ i, A j i * ‖v i‖)
    {C : ℝ} (hc : 0 ≤ C) (hs : ∀ j, ∑ i, A j i * exp (τ * dist (y j) (x i)) ≤ C) :
    ‖conjugate (weight fun i => τ * dist (x i) z)
      (weight fun j => τ * dist (y j) z) T‖ ≤ C := by
  exact row _ _ _ A ha hm hc (displacement z x y ht A ha hs)

/-- A high-sector estimate uses no row bound on the complementary
directions. The low projection can itself be conjugated. -/
theorem transverse {X : Type*} [MetricSpace X] (z : X) (x : I → X) (y : J → X)
    {τ : ℝ} (ht : 0 ≤ τ) (T : (∀ i, V i) →L[ℝ] (∀ j, W j))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : (∀ i, V i) →L[ℝ] Z) (R : Z ≃L[ℝ] Z)
    (A : J → I → ℝ) (ha : ∀ j i, 0 ≤ A j i)
    (hm : ∀ v, Q v = 0 → ∀ j, ‖T v j‖ ≤ ∑ i, A j i * ‖v i‖)
    {C : ℝ} (hc : 0 ≤ C) (hs : ∀ j, ∑ i, A j i * exp (τ * dist (y j) (x i)) ≤ C)
    (v : ∀ i, V i) (hv : conjugate (weight fun i => τ * dist (x i) z) R Q v = 0) :
    ‖conjugate (weight fun i => τ * dist (x i) z)
      (weight fun j => τ * dist (y j) z) T v‖ ≤ C * ‖v‖ := by
  obtain ⟨u, rfl⟩ := (weight (fun i => τ * dist (x i) z)).surjective v
  rw [intertwine] at hv ⊢
  have hu : Q u = 0 := R.injective (hv.trans (map_zero R).symm)
  exact pointwise _ _ _ _ A ha (hm u hu) hc (displacement z x y ht A ha hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
