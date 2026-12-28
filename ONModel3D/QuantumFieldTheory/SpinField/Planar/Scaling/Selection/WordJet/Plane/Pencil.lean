module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Series
import Mathlib.Tactic.Ring

/-! Honest directional readings of a formal multilinear expansion. No
symmetry or convergence radius is used. Every homogeneous degree is
split by the number of target-direction slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Finset PowerSeries
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ E ℝ) (x y : E)

def pencil : Form :=
  PowerSeries.mk fun d => ∑ h ∈ range (d+1), Polynomial.monomial h
    (p.changeOriginSeries h (d-h) (fun _ => x) (fun _ => y))

theorem pencil_graded : Graded (pencil p x y) := by
  intro d
  rw [pencil, coeff_mk]
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun h hh => (Polynomial.natDegree_monomial_le _).trans (mem_range_succ_iff.mp hh)

theorem pencil_coeff (d h : ℕ) : (coeff d (pencil p x y)).coeff h =
    if h ≤ d then p.changeOriginSeries h (d-h) (fun _ => x) (fun _ => y) else 0 := by
  rw [pencil, coeff_mk, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, sum_ite_eq', mem_range_succ_iff]

theorem pencil_pack {a : ℝ} (ha : 0 < a) :
    pack a (pencil p x y) = along p (a • x) y := by
  ext d h
  rw [coeff_pack, pencil_coeff, along, coeff_mk, coeff_mk]
  split
  · next hh =>
      rw [(p.changeOriginSeries h (d-h)).map_smul_univ (fun _ => a) (fun _ => x),
        prod_const, card_univ, Fintype.card_fin, smul_apply,
        smul_eq_mul, ← mul_assoc, inv_pow, ← pow_sub₀ _ ha.ne' hh]
  rw [mul_zero, mul_zero]

theorem split_degree (d j l : ℕ) (hd : j+l = d) :
    p.changeOriginSeries j l (fun _ => x) (fun _ => y) =
      ∑ s : Finset (Fin d) with s.card = l,
        p d (s.piecewise (fun _ => x) (fun _ => y)) := by
  subst d
  rw [Finset.sum_subtype (p := fun s : Finset (Fin (j+l)) => s.card = l) _ (by simp) (F := inferInstance)]
  simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply]

theorem pencil_sample (t : ℝ) (d : ℕ) :
    coeff d (sample t (pencil p x y)) = p d (fun _ => x + t • y) := by
  rw [coeff_sample, pencil, coeff_mk, Polynomial.eval_finsetSum]
  have ht (j : ℕ) : p.changeOriginSeries j (d-j) (fun _ => x) (fun _ => y) * t^j =
      p.changeOriginSeries j (d-j) (fun _ => x) (fun _ => t • y) := by
    rw [(p.changeOriginSeries j (d-j) (fun _ => x)).map_smul_univ (fun _ => t) (fun _ => y),
      prod_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  simp only [Polynomial.eval_monomial, ht]
  have he := (p d).map_add_univ (fun _ => x) (fun _ => t • y)
  refine Eq.trans ?_ he.symm
  have hm (s : Finset (Fin d)) (_ : s ∈ univ) : d - s.card ∈ range (d+1) :=
    mem_range_succ_iff.mpr (Nat.sub_le _ _)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  rw [split_degree p x (t • y) d j (d-j) (Nat.add_sub_of_le hj')]
  refine sum_congr ?_ fun _ _ => rfl
  ext s
  have hs := card_finset_fin_le s
  simp only [mem_filter, mem_univ, true_and]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
