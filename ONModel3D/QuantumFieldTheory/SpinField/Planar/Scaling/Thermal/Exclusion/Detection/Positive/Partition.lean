module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Realize

/-! Correct the entries of a finite rectangular compression before
smoothing the kernel. The orthogonal cells may have zero mass. Each
cell is divided by the square root of its regularized mass. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical


open InnerProductSpace (rankOne rankOne_apply norm_rankOne)
open scoped InnerProductSpace

structure Partition (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Type*) where
  cell : I → E
  bound : ∀ i, ‖cell i‖ ≤ 1
  orthogonal : ∀ i j, i ≠ j → ⟪cell i,cell j⟫_ℝ = 0

namespace Partition

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def regularize (w : I → E) (ho : ∀ i j, i ≠ j → ⟪w i,w j⟫_ℝ = 0)
    {δ : ℝ} (hδ : 0 < δ) : Partition E I where
  cell i := (Real.sqrt (‖w i‖^2+δ))⁻¹ • w i
  bound i := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),mul_one]
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right hδ.le)
  orthogonal i j hij := by
    rw [real_inner_smul_left,real_inner_smul_right,ho i j hij,mul_zero,mul_zero]

variable [Fintype I] (p : Partition E I)

def compress : E →L[ℝ] E := ∑ i, rankOne ℝ (p.cell i) (p.cell i)

theorem action (v : E) : p.compress v = ∑ i, ⟪p.cell i,v⟫_ℝ • p.cell i := by
  simp only [compress,sum_apply,rankOne_apply]

theorem inner_cell (v : E) (i : I) :
    ⟪p.cell i,p.compress v⟫_ℝ = ⟪p.cell i,v⟫_ℝ * ‖p.cell i‖^2 := by
  rw [p.action,inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  · intro j _ hji
    rw [real_inner_smul_right,p.orthogonal i j hji.symm,mul_zero]
  · simp

theorem short (v : E) : ‖p.compress v‖ ≤ ‖v‖ := by
  rcases (norm_nonneg (p.compress v)).eq_or_lt with h | h
  · exact h.ge.trans (norm_nonneg _)
  refine le_of_mul_le_mul_left ?_ h
  rw [← sq,← real_inner_self_eq_norm_sq]
  refine le_trans ?_ (real_inner_le_norm (p.compress v) v)
  conv_lhs =>
    lhs
    rw [p.action]
  conv_rhs =>
    lhs
    rw [p.action]
  rw [sum_inner,sum_inner]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_left,p.inner_cell,← mul_assoc,← sq]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (p.bound i))

theorem norm_compress : ‖p.compress‖ ≤ 1 :=
  p.compress.opNorm_le_bound zero_le_one fun v => by simpa using p.short v

def entry (Y : E →L[ℝ] E) (i j : I) := ⟪p.cell i,Y (p.cell j)⟫_ℝ

def assemble (b : I → I → ℝ) : E →L[ℝ] E :=
  ∑ i, ∑ j, b i j • rankOne ℝ (p.cell i) (p.cell j)

def middle (Y : E →L[ℝ] E) := p.compress.comp (Y.comp p.compress)

theorem middle_eq (Y : E →L[ℝ] E) : p.middle Y = p.assemble (p.entry Y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change p.compress (Y (p.compress v)) = _
  rw [p.action,p.action,map_sum]
  simp only [assemble,sum_apply,smul_apply,rankOne_apply,
    map_smul,inner_sum,real_inner_smul_right,Finset.sum_smul,smul_smul,entry]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem norm_middle {Y : E →L[ℝ] E} (hY : ‖Y‖ ≤ 1) : ‖p.middle Y‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) p.norm_compress).trans ?_)
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) p.norm_compress).trans hY)

def raise (Y : E →L[ℝ] E) := p.assemble (fun i j => max (p.entry Y i j) 0)

def loss (Y : E →L[ℝ] E) := ∑ i, ∑ j, max (-(p.entry Y i j)) 0

theorem raise_bound (Y : E →L[ℝ] E) : ‖p.raise Y - p.middle Y‖ ≤ p.loss Y := by
  rw [p.middle_eq,raise,assemble,assemble,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,norm_rankOne]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (p.bound i)).trans (p.bound j))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left ..)),← max_sub_sub_right,sub_self,zero_sub,
    max_comm]

def corrected (Y : E →L[ℝ] E) :=
  (max 1 ‖p.raise Y‖)⁻¹ • p.raise Y

theorem norm_corrected (Y : E →L[ℝ] E) : ‖p.corrected Y‖ ≤ 1 := by
  have hp : (0:ℝ) < max 1 ‖p.raise Y‖ := lt_max_of_lt_left zero_lt_one
  rw [corrected,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_le_iff₀ hp,mul_one]
  exact le_max_right ..

theorem correct_bound {Y : E →L[ℝ] E} (hY : ‖Y‖ ≤ 1) :
    ‖p.corrected Y - p.middle Y‖ ≤ 2 * p.loss Y := by
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.raise Y) _).trans
    (add_le_add ?_ (p.raise_bound Y))
  have hb := (norm_sub_norm_le (p.raise Y) (p.middle Y)).trans (p.raise_bound Y)
  rcases le_total ‖p.raise Y‖ 1 with h | h
  · rw [corrected,max_eq_left h,inv_one,one_smul,sub_self,norm_zero]
    exact (norm_nonneg _).trans (p.raise_bound Y)
  have hp := zero_lt_one.trans_le h
  rw [corrected,max_eq_right h,show ‖p.raise Y‖⁻¹ • p.raise Y - p.raise Y =
      (‖p.raise Y‖⁻¹ - 1) • p.raise Y by rw [sub_smul,one_smul],norm_smul,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ h)),
    neg_sub,sub_mul,one_mul,inv_mul_cancel₀ hp.ne']
  exact (sub_le_sub_left (p.norm_middle hY) _).trans hb

theorem nonnegative (Y : E →L[ℝ] E) {x y : E}
    (hx : ∀ i, 0 ≤ ⟪x,p.cell i⟫_ℝ) (hy : ∀ i, 0 ≤ ⟪y,p.cell i⟫_ℝ) :
    0 ≤ ⟪x,p.corrected Y y⟫_ℝ := by
  have hp : (0:ℝ) < max 1 ‖p.raise Y‖ := lt_max_of_lt_left zero_lt_one
  rw [corrected,smul_apply,real_inner_smul_right]
  refine mul_nonneg (inv_nonneg.mpr hp.le) ?_
  simp only [raise,assemble,sum_apply,inner_sum,smul_apply,rankOne_apply,
    real_inner_smul_right]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (le_max_right ..)
    (mul_nonneg ((hy j).trans_eq (real_inner_comm ..)) (hx i))

open FixedCenter.Large.Projection (lift)

theorem preserves {J : Type} [Fintype J] (p : Partition (Plane J) I)
    (Y : Plane J →L[ℝ] Plane J) (h : ∀ i, ∀ f : Test J,
      (∀ x, 0 ≤ f x) → 0 ≤ ⟪lift f,p.cell i⟫_ℝ) : Preserves (p.corrected Y) :=
  fun f g hf hg => p.nonnegative Y (fun i => h i f hf) (fun i => h i g hg)

end Partition
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
