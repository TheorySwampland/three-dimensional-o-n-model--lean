module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Tensor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Weight

/-! Schatten bounds for rectangular products of arbitrary suborders. In particular
the two-column identity works at exponent seven halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Matrix Table.Partition
open scoped Kronecker

variable {m n l k : Type} [Fintype m] [Fintype n] [Fintype l] [Fintype k] {p q c : ℝ}

/-- A bound of the p-norm of a rectangular array, independent of the decision
procedure on its column type. -/
def Cross (p : ℝ) (M : m → n → ℝ) (c : ℝ) : Prop :=
  ∀ [DecidableEq n], Schatten.norm p (Matrix.of M) ≤ c

variable [DecidableEq n]

theorem cross_iff {M : m → n → ℝ} : Cross p M c ↔ Schatten.norm p (Matrix.of M) ≤ c :=
  ⟨fun h => h,fun h d => by
    rename_i inst
    have e : d = inst := Subsingleton.elim _ _
    subst d
    exact h⟩

theorem norm_down (hp : 0 < p) (hq : p ≤ q) (M : Matrix m n ℝ) :
    Schatten.norm q M ≤ Schatten.norm p M := by
  have hq₀ := hp.trans_le hq
  refine (Real.rpow_le_rpow_iff (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _) hq₀).mp ?_
  have he := Real.sum_rpow_le_rpow_sum (f := fun i => Schatten.singular M i ^ p) univ
    (fun i _ => Real.rpow_nonneg (Schatten.singular_nonneg M i) _)
    ((one_le_div hp).mpr hq)
  rw [Schatten.norm_rpow hq₀]
  simpa only [← Schatten.norm_rpow hp,← Real.rpow_mul (Schatten.norm_nonneg _ _),
    ← Real.rpow_mul (Schatten.singular_nonneg M _),mul_div_cancel₀ _ hp.ne'] using he

theorem norm_tensor [DecidableEq k] (hp : 2 ≤ p) (M : Matrix m n ℝ) (N : Matrix l k ℝ) :
    Schatten.norm p (M ⊗ₖ N) ≤ Schatten.norm p M * Schatten.norm p N := by
  have hp' : 1 ≤ p/2 := by linarith
  have h := Cap.norm_tensor_le hp' (Schatten.posSemidef_transpose_mul M)
    (Schatten.posSemidef_transpose_mul N)
  rw [mul_kronecker_mul,show Mᵀ ⊗ₖ Nᵀ = (M ⊗ₖ N)ᵀ from rfl,
    Schatten.norm_transpose_mul_self hp',Schatten.norm_transpose_mul_self hp',
    Schatten.norm_transpose_mul_self hp',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg (Schatten.norm_nonneg _ _) (Schatten.norm_nonneg _ _))

theorem norm_size (hp : 2 ≤ p) (M : m → n → ℝ) :
    Schatten.norm p (Matrix.of M) ≤ size (fun x : m × n => M x.1 x.2) := by
  refine (norm_down (by norm_num : (0:ℝ) < 2) hp _).trans_eq ?_
  rw [size,Fintype.sum_prod_type,← Real.sqrt_sq (Schatten.norm_nonneg 2 (Matrix.of M)),
    Schatten.norm_two_sq]
  rfl

/-- Rectangular Schatten bounds are stable under all the product operations of
Table.Partition. -/
theorem isCross (hp : 2 ≤ p) : IsCross (fun M c => Cross p M c) where
  equiv {α β α' β'} _ _ _ _ M c h e f := by
    classical
    intro _
    exact (Schatten.norm_part_le (by linarith : 1 < p) (Matrix.of M)
      e.injective f.injective).trans h
  one := by
    intro α β _ _ _ _ _
    exact (norm_size hp _).trans_eq (by simp [size])
  prod {α β α' β'} _ _ _ _ M M' c c' h h' := by
    classical
    rw [cross_iff]
    exact (norm_tensor hp (Matrix.of M) (Matrix.of M')).trans (mul_le_mul h h'
      (Schatten.norm_nonneg _ _) ((Schatten.norm_nonneg _ _).trans h))
  add {α β} _ _ M M' c c' h h' := by
    intro _
    exact (Schatten.norm_add_le (by linarith : 1 < p) (Matrix.of M) (Matrix.of M')).trans
      (add_le_add h h')
  zero := by
    intro α β _ _ _
    exact (Schatten.norm_zero (m := α) (n := β) (by linarith : 1 < p)).le
  square := fun M => by intro _; exact norm_size hp M

omit [DecidableEq n] in
theorem Cross.mono {M : m → n → ℝ} (h : Cross p M c) {d : ℝ} (h' : c ≤ d) : Cross p M d :=
  by intro _; exact h.trans h'

omit [DecidableEq n] in
theorem Cross.transpose {M : m → n → ℝ} (hp : 1 ≤ p) (h : Cross p M c) :
    Cross p (fun j i => M i j) c := by
  classical
  intro _
  exact (Schatten.norm_transpose hp (Matrix.of M)).trans_le h

omit [DecidableEq n] in
theorem Cross.bound {M : m → n → ℝ} (hp : 1 ≤ p) (h : Cross p M c) :
    Bound M c := by
  classical
  exact bound_iff_top.mpr ⟨(Schatten.norm_nonneg _ _).trans h,
    (Schatten.top_le_norm hp (Matrix.of M)).trans h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
