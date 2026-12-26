module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Partition
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Fourier expansion of the shifted circle graph. Conservation makes the
power at vertex i exactly the number of incoming arrows, with no square
roots left even when the squared radius vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Finset MeasureTheory PhaseDiagram
open Large.Plane (charge charge_edge shifted_eq tableWeight tablePartition)
open Moderate.Exchange (edgeTable)
open XY.Current (Arrow monomial monomial_apply weight sector generating insertion
  complexTest hasSum_sector)
open scoped ComplexConjugate

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J t : E → ℝ} {w : V → ℝ}

def amplitude (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (a : Arrow E) : ℝ :=
  rate J t a * (√(w (tip u v a)) * √(w (tip v u a)))

theorem generating_eq (u v : E → V) (J t : E → ℝ) (w : V → ℝ) (x : V → Circle) :
    generating (character u v) (amplitude u v J t w) x =
      tableWeight (charge u v) (edgeTable u v J w) (Sum.elim t 0) x := by
  have he (A : C(V → Circle,ℂ)) : NormedSpace.exp A x = Complex.exp (A x) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (ContinuousMap.evalCLM ℂ x).continuous A
  rw [generating, he, ContinuousMap.sum_apply, Fintype.sum_prod_type, tableWeight,
    Fintype.sum_sum_type]
  simp only [edgeTable, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Complex.ofReal_zero,
    zero_mul, sum_const_zero, add_zero]
  refine congrArg Complex.exp (sum_congr rfl fun e _ => ?_)
  have hp : character u v (e,true) x = x (u e) / x (v e) := rfl
  have hn : character u v (e,false) x = (x (u e) / x (v e))⁻¹ := by
    rw [inv_div]
    rfl
  rw [Fintype.sum_bool, shifted_eq]
  simp only [ContinuousMap.smul_apply, XY.Current.complexTest_apply, hp, hn,
    Circle.coe_inv_eq_conj, charge_edge, Complex.real_smul, amplitude, tip, rate, bias,
    Bool.false_eq_true, ↓reduceIte]
  push_cast
  ring

theorem insertion_eq (u v : E → V) (J t : E → ℝ) (w : V → ℝ) :
    insertion 1 (generating (character u v) (amplitude u v J t w)) = Z u v J t w := by
  rw [XY.Current.insertion_apply, Z_eq, tablePartition]
  simp [generating_eq]

variable [DecidableEq V]

theorem prod_tip {A : Type*} [CommMonoid A] (u v : E → V) (f : V → A) (m : Flow E) :
    ∏ a, f (tip u v a) ^ m a = ∏ i, f i ^ count u v m i := by
  rw [← prod_fiberwise univ (tip u v)]
  refine prod_congr rfl fun i _ => ?_
  rw [count, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

/-- Conservation of multiplicity at each site in the zero Fourier sector. -/
theorem balance {m : Flow E} (h : monomial (character u v) m = 1) (i : V) :
    count u v m i = count v u m i := by
  have h1 (x : V → Circle) : (∏ j, x j ^ count u v m j) / ∏ j, x j ^ count v u m j = 1 := by
    rw [← prod_tip, ← prod_tip, ← prod_div_distrib]
    have hx : monomial (character u v) m x = 1 := by rw [h]; rfl
    rw [monomial_apply] at hx
    exact (prod_congr rfl fun a _ => (div_pow (x (tip u v a)) (x (tip v u a)) (m a)).symm).trans hx
  let q := (count u v m i : ℤ) - (count v u m i : ℤ)
  have hz (z : Circle) : z ^ q = 1 := by
    have hp (p : V → ℕ) : ∏ j, Pi.mulSingle i z j ^ p j = z ^ p i := by
      rw [prod_eq_single_of_mem i (mem_univ _), Pi.mulSingle_eq_same]
      intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, one_pow]
    rw [show q = _ from rfl, zpow_natCast_sub_natCast, ← hp (count u v m), ← hp (count v u m)]
    exact h1 _
  by_contra hn
  have hq : (q : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Int.ofNat_injective.ne hn))
  have he := hz (Circle.exp (Real.pi / (q : ℝ)))
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hq] at he
  exact Circle.exp_pi_ne_one he

theorem sector_eq (u v : E → V) (J t : E → ℝ) (hw : 0 ≤ w) (m : Flow E) :
    sector (character u v) (amplitude u v J t w) 1 m = term u v J t w m := by
  classical
  by_cases h : monomial (character u v) m = 1
  · simp only [term, atom, sector, one_mul, h, ↓reduceIte]
    let f (i : V) := √(w i)
    have he : (∏ a, (f (tip u v a) * f (tip v u a)) ^ m a) =
        ∏ i, w i ^ count u v m i := by
      simp only [mul_pow, prod_mul_distrib, prod_tip]
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [← balance h i, ← mul_pow, show f i * f i = w i from Real.mul_self_sqrt (hw i)]
    rw [← he, XY.Current.weight, XY.Current.weight, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [amplitude, mul_pow, div_mul_eq_mul_div]
  · simp [sector, term, atom, h]

theorem hasSum_term (u v : E → V) (J t : E → ℝ) (hw : 0 ≤ w) :
    HasSum (term u v J t w) (Z u v J t w) := by
  have h := hasSum_sector (character u v) (amplitude u v J t w) 1
  rw [insertion_eq] at h
  exact h.congr_fun fun m => (sector_eq u v J t hw m).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
