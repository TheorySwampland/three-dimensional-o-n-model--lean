module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Local
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Two copies of the angles with different couplings. In the sum and the
difference of the angles every edge gives a product of two cosines and a product
of two sines, and all monomials have nonnegative integrals. Hence the product of
the two partition functions grows with both coefficients,
research/critical-state/work/moderate.md, section 7.1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

/-- The sine of one edge, with the angle moved by `i a`. -/
def crossing (p : XY.Charge I) (a : ℝ) (x : I → Circle) : ℂ :=
  (Real.cosh a * XY.im (p x) : ℝ) + Complex.I * (Real.sinh a * XY.re (p x) : ℝ)

omit [Fintype I] in
theorem continuous_crossing (p : XY.Charge I) (a : ℝ) : Continuous (crossing p a) :=
  (Complex.continuous_ofReal.comp (continuous_const.mul (XY.continuous_im.comp
    (map_continuous p)))).add (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (XY.continuous_re.comp (map_continuous p)))))

omit [Fintype I] in
theorem conj_crossing (p : XY.Charge I) (a : ℝ) (x : I → Circle) :
    conj (crossing p a x) = -crossing p a x⁻¹ := by
  apply Complex.ext <;> simp [crossing, XY.re, XY.im]

omit [Fintype I] in
theorem shifted_mul (p : XY.Charge I) (s d : ℝ) (x y : I → Circle) :
    shifted p (s+d) (x*y) = shifted p s x * shifted p d y - crossing p s x * crossing p d y := by
  have h2 : XY.re (p (x*y)) = XY.re (p x) * XY.re (p y) - XY.im (p x) * XY.im (p y) := by
    rw [map_mul, XY.real_mul]
  have h4 : XY.im (p (x*y)) = XY.im (p x) * XY.re (p y) + XY.re (p x) * XY.im (p y) := by
    rw [map_mul]
    simp only [XY.re, XY.im, Circle.coe_mul, Complex.mul_im]
    ring
  simp only [shifted, crossing, h2, h4, Real.cosh_add, Real.sinh_add]
  apply Complex.ext <;> simp <;> ring

omit [Fintype I] in
theorem shifted_div (p : XY.Charge I) (s d : ℝ) (x y : I → Circle) :
    shifted p (s-d) (x/y) = shifted p s x * shifted p d y + crossing p s x * crossing p d y := by
  have h1 : XY.re (p (x/y)) = XY.re (p x) * XY.re (p y) + XY.im (p x) * XY.im (p y) := by
    rw [map_div, XY.real_div]
  have h3 : XY.im (p (x/y)) = XY.im (p x) * XY.re (p y) - XY.re (p x) * XY.im (p y) := by
    rw [map_div, div_eq_mul_inv]
    simp only [XY.re, XY.im, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  simp only [shifted, crossing, h1, h3, Real.cosh_sub, Real.sinh_sub]
  apply Complex.ext <;> simp <;> ring

/-- The product of two cosines or of two sines across an edge, with a sign on the second sheet
when the last label is `true`. -/
def sheet (q : E → XY.Charge I) (a : E → ℝ) (t : (E × Bool) × Bool) :
    C(Bool × ((I → Circle) × (I → Circle)),ℂ) :=
  ⟨fun z => (if t.2 && !z.1 then (-1:ℂ) else 1) *
      (if t.1.2 then -(crossing (q t.1.1) (a t.1.1) z.2.1 * crossing (q t.1.1) (a t.1.1) z.2.2)
        else shifted (q t.1.1) (a t.1.1) z.2.1 * shifted (q t.1.1) (a t.1.1) z.2.2), by
    have hs : Continuous fun z : Bool × ((I → Circle) × (I → Circle)) =>
        (if t.2 && !z.1 then (-1:ℂ) else 1) :=
      (continuous_of_discreteTopology (f := fun b : Bool => if t.2 && !b then (-1:ℂ) else 1)).comp
        continuous_fst
    have hc := continuous_crossing (q t.1.1) (a t.1.1)
    have hd : Continuous (shifted (q t.1.1) (a t.1.1)) :=
      (continuous_shifted (q t.1.1)).comp (continuous_const.prodMk continuous_id)
    refine hs.mul ?_
    split
    · exact ((hc.comp (continuous_fst.comp continuous_snd)).mul
        (hc.comp (continuous_snd.comp continuous_snd))).neg
    · exact (hd.comp (continuous_fst.comp continuous_snd)).mul
        (hd.comp (continuous_snd.comp continuous_snd))⟩

omit [Fintype I] [Fintype E] in
theorem sheet_monomial (q : E → XY.Charge I) (a : E → ℝ)
    {F : C(Bool × ((I → Circle) × (I → Circle)),ℂ)}
    (hF : F ∈ Submonoid.closure (Set.range (sheet q a))) :
    ∃ (Q : C(I → Circle,ℂ)) (r s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ x, conj (Q x) = r * Q x⁻¹) ∧ (∀ x y, F (true,x,y) = r * (Q x * Q y)) ∧
        ∀ x y, F (false,x,y) = s * (r * (Q x * Q y)) := by
  induction hF using Submonoid.closure_induction with
  | mem F hF =>
    obtain ⟨⟨⟨e,k⟩,b⟩,rfl⟩ := hF
    have hs : ((if b then -1 else 1 : ℝ) = 1 ∨ (if b then -1 else 1 : ℝ) = -1) := by
      cases b <;> simp
    cases k
    · refine ⟨⟨shifted (q e) (a e),(continuous_shifted (q e)).comp
        (continuous_const.prodMk continuous_id)⟩,1,if b then -1 else 1,hs,fun x => ?_,
          fun x y => ?_,fun x y => ?_⟩
      · simp [conj_shifted]
      · simp [sheet]
      · cases b <;> simp [sheet]
    · refine ⟨⟨crossing (q e) (a e),continuous_crossing _ _⟩,-1,if b then -1 else 1,hs,
        fun x => ?_,fun x y => ?_,fun x y => ?_⟩
      · simp [conj_crossing]
      · simp [sheet]
      · cases b <;> simp [sheet]
  | one => exact ⟨1,1,1,.inl rfl,by simp,by simp,by simp⟩
  | mul F G _ _ hF hG =>
    obtain ⟨Q,r,s,hs,hQ,h1,h2⟩ := hF
    obtain ⟨R,r',s',hs',hR,k1,k2⟩ := hG
    refine ⟨Q*R,r*r',s*s',?_,fun x => ?_,fun x y => ?_,fun x y => ?_⟩
    · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
    · simp only [ContinuousMap.mul_apply, map_mul, hQ, hR]
      push_cast
      ring
    · simp only [ContinuousMap.mul_apply, h1, k1]
      push_cast
      ring
    · simp only [ContinuousMap.mul_apply, h2, k2]
      push_cast
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
