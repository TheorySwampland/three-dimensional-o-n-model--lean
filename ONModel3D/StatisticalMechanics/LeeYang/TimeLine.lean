module

public import ONModel3D.StatisticalMechanics.LeeYang.Curve
public import ONModel3D.StatisticalMechanics.LeeYang.Flow
public import ONModel3D.StatisticalMechanics.LeeYang.Termination
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A monic polynomial curve through an arbitrary time τ in the wave
evolution, continuity/cone-heat.md, lines 72–87 and 121–122. The
outer variable runs along the line and the inner variable is the time
increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open Polynomial
open MvPolynomial (affineLineRestriction)

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P : MvPolynomial ι ℝ}
    {s : ι} {a b : ι → ℝ} {v : E → ι → ℝ} {η τ : ℝ}

def timeLine (d : ℕ) (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η τ : ℝ)
    (P : MvPolynomial ι ℝ) (a : ι → ℝ) : ℝ[X][X] :=
  C (C (MvPolynomial.eval b P)⁻¹) * ∑ n ∈ Finset.range (d+1),
    C ((C τ + X)^n * C (n.factorial:ℝ)⁻¹) *
      (affineLineRestriction a b ((step s b v η)^[n] P)).map C

theorem specialize_timeLine (d : ℕ) (s : ι) (b : ι → ℝ) (v : E → ι → ℝ) (η τ : ℝ)
    (P : MvPolynomial ι ℝ) (a : ι → ℝ) (u : ℝ) :
    specialize (timeLine d s b v η τ P a) u =
      C (MvPolynomial.eval b P)⁻¹ * affineLineRestriction a b (evolve d s b v η (τ+u) P) := by
  have hs (f : ℕ → ℝ[X][X]) :
      (∑ i ∈ Finset.range (d+1), f i).map (evalRingHom u) =
        ∑ i ∈ Finset.range (d+1), (f i).map (evalRingHom u) :=
    _root_.map_sum (mapRingHom (evalRingHom u)) f _
  have hC : (evalRingHom u).comp C = RingHom.id ℝ := by ext; simp
  rw [timeLine,specialize,Polynomial.map_mul,map_C,coe_evalRingHom,eval_C,hs,evolve]
  apply congrArg (_ * ·)
  unfold affineLineRestriction
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.map_mul,map_C,coe_evalRingHom,eval_mul,eval_pow,eval_add,eval_C,eval_X,
    eval_C,Polynomial.map_map,hC,Polynomial.map_id,
    _root_.map_mul (MvPolynomial.eval₂Hom _ _),MvPolynomial.eval₂Hom_C,div_eq_mul_inv]

theorem monic_timeLine (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (hb : MvPolynomial.eval b P ≠ 0)
    (hs : b s = 0) (v : E → ι → ℝ) (η τ : ℝ) (a : ι → ℝ) :
    (timeLine d s b v η τ P a).Monic := by
  have hdeg (u : ℝ) : (specialize (timeLine d s b v η τ P a) u).natDegree = d := by
    rw [specialize_timeLine,natDegree_C_mul (inv_ne_zero hb)]
    apply (evolve_homogeneous s b v η (τ+u) hd hP).natDegree_affineLineRestriction_eq
    rwa [eval_evolve_of_zero _ _ _ _ _ _ hs]
  refine monic_of_specialize (fun u => ?_) hdeg
  rw [Monic.def,leadingCoeff,hdeg,specialize_timeLine,coeff_C_mul,
    (evolve_homogeneous s b v η (τ+u) hd hP).coeff_affineLineRestriction,
    eval_evolve_of_zero _ _ _ _ _ _ hs,inv_mul_cancel₀ hb]

theorem variation_timeLine (hP : P.IsHomogeneous d) (hb : b s = 0)
    (hv : ∀ i, v i s = 0) (η τ : ℝ) (a : ι → ℝ) :
    variation (timeLine d s b v η τ P a) =
      C (MvPolynomial.eval b P)⁻¹ *
        affineLineRestriction a b (step s b v η (evolve d s b v η τ P)) := by
  apply Polynomial.funext
  intro t
  have h := hasDerivAt_variation (timeLine d s b v η τ P a) t
  simp only [specialize_timeLine,eval_mul,eval_C,line_eval] at h
  rw [eval_mul,eval_C,line_eval]
  exact h.unique ((hasDerivAt_shift_evolve (iterate_step_zero hb hv η hP) (a+t • b) τ).const_mul (MvPolynomial.eval b P)⁻¹)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
