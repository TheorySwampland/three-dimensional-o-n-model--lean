module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Representative
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Linear arcs distinguish formal series over the complex numbers.
The homogeneous polynomial at a fixed degree is recovered by one jet
reading, without any convergence assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open MvPowerSeries Selection.Terminal Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet)

variable {β : Type} [Fintype β] (w : β → ℂ)

def lineValue (i : β) : MvPowerSeries Unit ℂ := PowerSeries.C (w i) * PowerSeries.X

omit [Fintype β] in
theorem line_zero (i : β) : constantCoeff (lineValue w i) = 0 := by
  change PowerSeries.constantCoeff (PowerSeries.C (w i) * PowerSeries.X) = 0
  rw [map_mul,PowerSeries.constantCoeff_X,mul_zero]

def line : Arc β := substAlgHom (hasSubst_of_constantCoeff_zero (line_zero w))

theorem line_local : IsLocalHom (line w) := by
  constructor
  intro p hp
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  intro hz
  apply (hp.map PowerSeries.constantCoeff).ne_zero
  unfold line
  rw [substAlgHom_apply]
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (line_zero w)) (line_zero w) hz

theorem line_X (i : β) : line w (X i) = PowerSeries.C (w i) * PowerSeries.X :=
  substAlgHom_X (hasSubst_of_constantCoeff_zero (line_zero w)) _

theorem line_monomial (d : β →₀ ℕ) (z : ℂ) :
    line w (monomial d z) =
      PowerSeries.C (MvPolynomial.eval w (MvPolynomial.monomial d z)) * PowerSeries.X^d.degree := by
  rw [monomial_eq',Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_mul,map_prod]
  have hc : line w (C z) = PowerSeries.C z := (line w).commutes z
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_mul PowerSeries.C,map_prod PowerSeries.C]
  simp only [hc,map_pow,line_X,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum,← mul_assoc]

def layer (p : MvPowerSeries β ℂ) (n : ℕ) : MvPolynomial β ℂ :=
  ∑ d ∈ Jet.box β n, MvPolynomial.monomial d (if n = d.degree then coeff d p else 0)

theorem line_coeff (p : MvPowerSeries β ℂ) (n : ℕ) :
    PowerSeries.coeff n (line w p) = MvPolynomial.eval w (layer p n) := by
  classical
  let q := ∑ d ∈ Jet.box β n, monomial d (coeff d p)
  let u := (readJet n).comp (line w)
  have hl : IsLocalHom u := by
    have ha := line_local w
    have hb := readJet_local n
    exact ⟨fun x hx => isUnit_of_map_unit (line w) x (isUnit_of_map_unit (readJet n) _ hx)⟩
  have hz : reduction n (line w (p-q)) = 0 := by
    apply Jet.finite_reading u hl
    intro d hd
    unfold q
    rw [map_sub,map_sum,Finset.sum_eq_single_of_mem d hd,coeff_monomial_same,sub_self]
    exact fun l _ hl => coeff_monomial_ne hl.symm _
  have he := (reduction_zero _ _).mp hz n le_rfl
  rw [map_sub,map_sub,sub_eq_zero] at he
  rw [he,layer,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [line_monomial,PowerSeries.coeff_C_mul_X_pow]
  split
  · rfl
  rw [map_zero,map_zero]

theorem line_ext {p q : MvPowerSeries β ℂ} (h : ∀ w, line w p = line w q) : p = q := by
  classical
  have he (n : ℕ) : layer (p-q) n = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [← line_coeff,map_sub,h,sub_self,map_zero,map_zero]
  apply sub_eq_zero.mp
  ext d
  have hm : d ∈ Jet.box β d.degree := Finset.mem_Iic.mpr fun i => Finsupp.le_degree i d
  have hz := congrArg (fun t : MvPolynomial β ℂ => t.coeff d) (he d.degree)
  simp only [layer,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,AddMonoidAlgebra.coeff_zero] at hz
  rw [Finset.sum_eq_single_of_mem d hm] at hz
  · simpa using hz
  exact fun b _ hb => ite_eq_right hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
