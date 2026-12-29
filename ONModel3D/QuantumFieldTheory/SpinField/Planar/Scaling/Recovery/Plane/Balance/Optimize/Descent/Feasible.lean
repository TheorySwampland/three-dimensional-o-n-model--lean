module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Interval
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Interval
public import UniqueCFT.Entropy.SSA.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The direction toward a logarithmic test stays in the spectral interval
for sufficiently small positive steps, even at its endpoints. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize

open Matrix Set Filter
open scoped Topology MatrixOrder Matrix.Norms.L2Operator

private theorem scalar_feasible {L d t : ℝ} (hlo : Real.exp (-L) ≤ d) (hhi : d ≤ Real.exp L)
    (ht₁ : t ≤ 1) (ht₂ : t ≤ Real.exp (-2*L)) :
    Real.exp (-L) ≤ d*(1+t*(-L-Real.log d)) ∧
      d*(1+t*(L-Real.log d)) ≤ Real.exp L := by
  have hd := (Real.exp_pos (-L)).trans_le hlo
  have hl := Real.log_le_log (Real.exp_pos (-L)) hlo
  have hh := Real.log_le_log hd hhi
  rw [Real.log_exp] at hl hh
  have hupper : 1 + t*(L-Real.log d) ≤ Real.exp (L-Real.log d) := by
    have hu := mul_le_of_le_one_left (sub_nonneg.mpr hh) ht₁
    linarith only [hu,Real.add_one_le_exp (L-Real.log d)]
  let x := L + Real.log d
  have hx : 0 ≤ x := by dsimp only [x]; linarith only [hl]
  have hxt : t ≤ Real.exp (-x) :=
    ht₂.trans (Real.exp_le_exp.mpr (by dsimp only [x]; linarith only [hh]))
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  have hlower : Real.exp (-x) ≤ 1-t*x := by
    linarith only [he,mul_le_mul_of_nonneg_right hxt hx]
  constructor
  · have hed : d * Real.exp (-x) = Real.exp (-L) := by
      rw [show -x = -L-Real.log d by dsimp only [x]; ring, Real.exp_sub, Real.exp_log hd]
      rw [mul_comm,div_mul_cancel₀ _ hd.ne']
    rw [← hed,show -L-Real.log d = -x by dsimp only [x]; ring]
    simpa only [mul_neg,sub_eq_add_neg] using mul_le_mul_of_nonneg_left hlower hd.le
  · refine (mul_le_mul_of_nonneg_left hupper hd.le).trans_eq ?_
    rw [Real.exp_sub,Real.exp_log hd,mul_comm,div_mul_cancel₀ _ hd.ne']

variable {I : Type} [Fintype I] [DecidableEq I] {h B : Matrix I I ℝ} {L : ℝ}

omit [Fintype I] [DecidableEq I] in
private theorem matrix_smul_mono {A B : Matrix I I ℝ} (hab : A ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    t • A ≤ t • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hab).smul ht

theorem feasible (hh : h ∈ box I L) (D : UniqueCFT.Entropy.SSA.Resolution h)
    (hB : (-L) • (1 : Matrix I I ℝ) ≤ B) (hB' : B ≤ L • (1 : Matrix I I ℝ)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      h + t • (CFC.sqrt h * (B - D.U * diagonal (fun i => Real.log (D.val i)) * D.Uᵀ) *
        CFC.sqrt h) ∈ box I L := by
  let U : unitary (Matrix I I ℝ) := ⟨D.U,by
    rw [Unitary.mem_iff,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
    exact ⟨D.left,D.right⟩⟩
  let e := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  let S := CFC.sqrt h
  let X := D.U * diagonal (fun i => Real.log (D.val i)) * D.Uᵀ
  have he (A : Matrix I I ℝ) : e A = D.U * A * D.Uᵀ := by
    simp only [e,Unitary.conjStarAlgAut_apply,U,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  have heh : e (diagonal D.val) = h := (he _).trans D.factor.symm
  have heX : e (diagonal (fun i => Real.log (D.val i))) = X := he _
  have hscalar (a : ℝ) : e (diagonal (fun _ => a)) = a • (1 : Matrix I I ℝ) := by
    rw [← scalar_diagonal,map_smul,map_one]
  have hlo : ∀ i, Real.exp (-L) ≤ D.val i :=
    diagonal_order.mp ((map_le_map_iff e).mp (by rw [hscalar,heh]; exact hh.1))
  have hhi : ∀ i, D.val i ≤ Real.exp L :=
    diagonal_order.mp ((map_le_map_iff e).mp (by rw [hscalar,heh]; exact hh.2))
  have heS : e (diagonal (fun i => Real.sqrt (D.val i))) = S := by
    have hs : 0 ≤ e (diagonal (fun i => Real.sqrt (D.val i))) := by
      simpa only [map_zero] using ((map_le_map_iff e).mpr
        (PosSemidef.diagonal (fun i => Real.sqrt_nonneg (D.val i))).nonneg)
    symm
    apply (CFC.sqrt_eq_iff h _ (positive hh).posSemidef.nonneg hs).mpr
    rw [← map_mul,diagonal_mul_diagonal]
    simp only [Real.mul_self_sqrt (D.nonneg _),heh]
  have hS : 0 ≤ S := CFC.sqrt_nonneg h
  filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (Real.exp_pos (-2*L)))] with t ht
  have hstep (a : ℝ) : h+t • (S*(a • (1 : Matrix I I ℝ)-X)*S) =
      e (diagonal (fun i => D.val i*(1+t*(a-Real.log (D.val i))))) := by
    conv_lhs =>
      rw [← heh, ← heS, ← heX, ← hscalar a, ← map_sub, ← map_mul, ← map_mul, ← map_smul,
        ← map_add, diagonal_sub, diagonal_mul_diagonal, diagonal_mul_diagonal,
        ← diagonal_smul, diagonal_add]
    apply congrArg (fun v : I → ℝ => e (diagonal v))
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    calc
      _ = D.val i + t*((Real.sqrt (D.val i))^2*(a-Real.log (D.val i))) := by ring
      _ = _ := by rw [Real.sq_sqrt (D.nonneg i)]; ring
  have hb (i : I) := scalar_feasible (hlo i) (hhi i)
    (ht.2.trans (min_le_left _ _)) (ht.2.trans (min_le_right _ _))
  change _ ≤ h+t • (S*(B-X)*S) ∧ h+t • (S*(B-X)*S) ≤ _
  constructor
  · refine le_trans ?_ (add_le_add le_rfl (matrix_smul_mono
      (conjugate_le_conjugate_of_nonneg (sub_le_sub_right hB X) hS) ht.1.le))
    rw [hstep, ← hscalar]
    exact (map_le_map_iff e).mpr (diagonal_order.mpr fun i => (hb i).1)
  · refine le_trans (add_le_add le_rfl (matrix_smul_mono
      (conjugate_le_conjugate_of_nonneg (sub_le_sub_right hB' X) hS) ht.1.le)) ?_
    rw [hstep, ← hscalar]
    exact (map_le_map_iff e).mpr (diagonal_order.mpr fun i => (hb i).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Optimize
end
