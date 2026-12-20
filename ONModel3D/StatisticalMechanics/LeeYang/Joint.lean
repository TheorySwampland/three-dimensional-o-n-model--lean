module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
public import ONModel3D.StatisticalMechanics.LeeYang.Closed
import Mathlib.LinearAlgebra.Lagrange

/-! Joint continuity under directional differentiation of a homogeneous
family, continuity/cone-heat.md, lines 38–43, 51–58 and 89. Interpolation
uses the same finite set of nodes at every parameter value. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial
open MvPolynomial (affineLineRestriction)

variable {d : ℕ} {A : Type*} [TopologicalSpace A]

theorem continuous_coeff_of_natDegree_le {P : A → ℝ[X]}
    (hd : ∀ b, (P b).natDegree ≤ d)
    (hc : ∀ t : ℝ, Continuous (fun b => (P b).eval t)) (n : ℕ) :
    Continuous (fun b => (P b).coeff n) := by
  let s := Finset.range (d+1)
  let v : ℕ → ℝ := fun i => i
  have hv : Set.InjOn v (s : Set ℕ) := Nat.cast_injective.injOn
  have he (b : A) : (P b).coeff n =
      ∑ i ∈ s, (P b).eval (v i) * (Lagrange.basis s v i).coeff n := by
    have hlt : (P b).natDegree < s.card := by simpa [s] using hd b
    have hg : (P b).degree < s.card := degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
    conv_lhs => rw [Lagrange.eq_interpolate hv hg, Lagrange.interpolate_apply]
    simp only [finsetSum_coeff, coeff_C_mul]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (hc (v i)).mul_const _

variable {ι : Type*} [Fintype ι] {F : A → MvPolynomial ι ℝ} {v : A → ι → ℝ}

theorem continuous_dir (hh : ∀ b, (F b).IsHomogeneous d)
    (hc : Continuous (fun p : A × (ι → ℝ) => MvPolynomial.eval p.2 (F p.1)))
    (hv : Continuous v) :
    Continuous (fun p : A × (ι → ℝ) => MvPolynomial.eval p.2 (dir (v p.1) (F p.1))) := by
  let P (p : A × (ι → ℝ)) := affineLineRestriction p.2 (v p.1) (F p.1)
  have hd (p) : (P p).natDegree ≤ d :=
    (hh p.1).natDegree_affineLineRestriction_le _ _
  have ht (t : ℝ) : Continuous (fun p => (P p).eval t) := by
    have hg : Continuous (fun p : A × (ι → ℝ) => (p.1, p.2 + t • v p.1)) :=
      continuous_fst.prodMk (continuous_snd.add ((hv.comp continuous_fst).const_smul t))
    have hc' := hc.comp hg
    simp only [Function.comp_def] at hc'
    simp only [P, line_eval]
    exact hc'
  have he (p : A × (ι → ℝ)) :
      MvPolynomial.eval p.2 (dir (v p.1) (F p.1)) = (P p).coeff 1 := by
    rw [← line_zero _ _ (v p.1), ← derivative_line, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [P]
  simp_rw [he]
  exact continuous_coeff_of_natDegree_le hd ht 1

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
