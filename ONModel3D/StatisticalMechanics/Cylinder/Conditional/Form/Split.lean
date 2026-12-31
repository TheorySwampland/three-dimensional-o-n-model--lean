module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Continuity
import Mathlib.Tactic

/-! On each sign orbit a quadratic form splits into a visible constant
and weighted two-site terms. Put the deterministic linear term on
the diagonal, keeping absolute row sums at most two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

variable (d : T → T → ℝ) (w : T → ℝ)

def visible (σ : T → Spin N) :=
  ∑ i, ∑ j, d i j * ∑ c ∈ univ.erase 0, (σ i).val c * (σ j).val c

def pair (i j : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  d i j * token i j σ ε + diag i j * (w i * val i σ ε)

def size (i j : T) := |d i j| + diag i j * |w i|

omit [AddCommGroup T] [DecidableEq T] in
theorem sample_eq (σ : T → Spin N) (ε : T → ℤˣ) :
    sample d w σ ε = (∑ i, ∑ j, d i j * (val i σ ε * val j σ ε)) +
      (∑ i, w i * val i σ ε) + visible d σ := by
  have he (i j : T) : ⟪(flip 0 ε σ i).val,(flip 0 ε σ j).val⟫_ℝ =
      val i σ ε * val j σ ε + ∑ c ∈ univ.erase 0, (σ i).val c * (σ j).val c := by
    have hi : ⟪(flip 0 ε σ i).val,(flip 0 ε σ j).val⟫_ℝ =
        ∑ c, (flip 0 ε σ i).val c * (flip 0 ε σ j).val c := by
      simp [PiLp.inner_apply,mul_comm]
    rw [hi,← add_sum_erase _ _ (mem_univ (0 : Fin N))]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun _ hc => ?_)
    rw [FixedCenter.Large.Sign.flip_other _ _ _ (ne_of_mem_erase hc),
      FixedCenter.Large.Sign.flip_other _ _ _ (ne_of_mem_erase hc)]
  have hv (i : T) : axis (flip 0 ε σ) i = val i σ ε := rfl
  simp only [sample,value,he,hv,mul_add,sum_add_distrib,visible]
  ring

omit [AddCommGroup T] in
theorem sample_pairs (σ : T → Spin N) :
    sample d w σ = fun ε => (∑ i, ∑ j, pair d w i j σ ε) + visible d σ := by
  funext ε
  rw [sample_eq]
  simp only [pair,token,sum_add_distrib,← sum_mul,sum_diag,one_mul]

omit [AddCommGroup T] [Fintype T] in
theorem size_nonneg (i j : T) : 0 ≤ size d w i j :=
  add_nonneg (abs_nonneg _) (mul_nonneg (diag_le _ _) (abs_nonneg _))

omit [AddCommGroup T] in
theorem rows (hd : Regular d w) : Rows (size d w) 2 := by
  refine ⟨size_nonneg d w,fun i j => ?_,fun i => ?_⟩
  · by_cases h : i = j
    · subst j
      rfl
    simp [size,diag,h,Ne.symm h,hd.symm i j]
  simp only [size,sum_add_distrib,← sum_mul,sum_diag,one_mul]
  exact (add_le_add (hd.row i) (hd.linear i)).trans_eq (by norm_num)

omit [Fintype T] in
theorem pair_reading (N : ℕ+) (p : Site →+ T) (i j : T) :
    Reading (pair (N := N) d w i j) (near p i ∪ near p j) (size d w i j) := by
  have ht := token_reading N p i j
  have hv (σ : T → Spin N) := (val_local i σ).mono
    (singleton_subset_iff.mpr (mem_union_left (near p j) (near_self p i))) le_rfl
  refine ⟨fun ε => (continuous_const.mul (ht.continuous ε)).add
    (continuous_const.mul (continuous_const.mul (continuous_val i ε))),fun σ =>
      ⟨fun ε => ?_,fun ε δ hδ => ?_⟩⟩
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((ht.valid σ).bound _)
    rw [abs_mul,abs_of_nonneg (diag_le _ _),abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) ((hv σ).bound _))
      (diag_le _ _)
  rw [pair,pair,(ht.valid σ).read ε δ hδ,(hv σ).read ε δ hδ]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
