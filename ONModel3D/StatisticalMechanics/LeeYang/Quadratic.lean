module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! Hyperbolicity of the quadratic factors and their products in
continuity/cone-source.md, lines 48–67, equation (4). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial

variable {ι α : Type*} {P Q : MvPolynomial ι ℝ} {e : ι → ℝ}

theorem hyperbolic_quadratic (hP : P.IsHomogeneous 2) (he : 0 < eval e P)
    (hn : ∀ x : ι → ℝ, ∃ t : ℝ, eval (x + t • e) P ≤ 0) : P.HyperbolicAt e := by
  refine ⟨he.ne', fun x => ?_⟩
  let q := affineLineRestriction x e P
  have hd : q.natDegree = 2 := hP.natDegree_affineLineRestriction_eq x e he.ne'
  have hl : 0 ≤ q.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hd, hP.coeff_affineLineRestriction]
    exact he.le
  have htop : Tendsto q.eval atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hd]; decide)) hl
  obtain ⟨t, ht⟩ := hn x
  have ht' : q.eval t ≤ 0 := (line_eval P x e t).trans_le ht
  obtain ⟨s, hts, hs⟩ :=
    ((eventually_ge_atTop t).and (htop.eventually (eventually_ge_atTop 0))).exists
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc hts q.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (q.eval t) (q.eval s) from ⟨ht', hs⟩)
  exact Polynomial.Splits.of_natDegree_eq_two hd hr

theorem hyperbolic_mul (hp : P.HyperbolicAt e) (hq : Q.HyperbolicAt e) :
    (P * Q).HyperbolicAt e := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hp.1 hq.1, fun x => ?_⟩
  rw [line_mul]
  exact (hp.2 x).mul (hq.2 x)

theorem hyperbolic_prod (S : Finset α) (f : α → MvPolynomial ι ℝ)
    (h : ∀ i ∈ S, (f i).HyperbolicAt e) : (∏ i ∈ S, f i).HyperbolicAt e := by
  constructor
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => (h i hi).1
  · intro x
    rw [affineLineRestriction, map_prod]
    exact Polynomial.Splits.prod fun i hi => (h i hi).2 x

theorem hyperbolic_C {r : ℝ} (hr : r ≠ 0) (e : ι → ℝ) :
    (C r).HyperbolicAt e := by
  refine ⟨by rwa [eval_C], fun x => ?_⟩
  rw [line_C]
  exact Polynomial.Splits.C _

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
