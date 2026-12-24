module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Imaginary
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Sums and differences of two copies of the angles. The two tables of
imaginary angles combine in the same way, and Cauchy's inequality in the
common expansion compares a table with its double,
continuity/density-energy.md, lines 122–140. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory PhaseDiagram
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

omit [Fintype I] in
/-- The addition formula for the shifted cosines of two copies. -/
theorem shifted_add (p : XY.Charge I) (s d : ℝ) (x y : I → Circle) :
    shifted p (s-d) (x/y) + shifted p (s+d) (x*y) = 2 * (shifted p s x * shifted p d y) := by
  have h1 : XY.re (p (x/y)) = XY.re (p x) * XY.re (p y) + XY.im (p x) * XY.im (p y) := by
    rw [map_div, XY.real_div]
  have h2 : XY.re (p (x*y)) = XY.re (p x) * XY.re (p y) - XY.im (p x) * XY.im (p y) := by
    rw [map_mul, XY.real_mul]
  have h3 : XY.im (p (x/y)) = XY.im (p x) * XY.re (p y) - XY.re (p x) * XY.im (p y) := by
    rw [map_div, div_eq_mul_inv]
    simp only [XY.re, XY.im, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h4 : XY.im (p (x*y)) = XY.im (p x) * XY.re (p y) + XY.re (p x) * XY.im (p y) := by
    rw [map_mul]
    simp only [XY.re, XY.im, Circle.coe_mul, Complex.mul_im]
    ring
  simp only [shifted, h1, h2, h3, h4, Real.cosh_sub, Real.sinh_sub, Real.cosh_add, Real.sinh_add]
  push_cast
  linear_combination (-2) * Complex.sinh s * Complex.sinh d * XY.im (p x) * XY.im (p y) *
    Complex.I_sq

/-- The product of the shifted cosines of two copies, for three pairs of tables. -/
def crossed (q : E → XY.Charge I) (s d : Fin 3 → E → ℝ) (e : E) :
    C(Fin 3 × ((I → Circle) × (I → Circle)),ℂ) :=
  ⟨fun z => shifted (q e) (s z.1 e) z.2.1 * shifted (q e) (d z.1 e) z.2.2, by
    have hs (r : Fin 3 → E → ℝ) : Continuous
        (fun z : Fin 3 × ((I → Circle) × (I → Circle)) => r z.1 e) :=
      (continuous_of_discreteTopology (f := fun k : Fin 3 => r k e)).comp continuous_fst
    exact ((continuous_shifted (q e)).comp ((hs s).prodMk (continuous_fst.comp continuous_snd))).mul
      ((continuous_shifted (q e)).comp ((hs d).prodMk (continuous_snd.comp continuous_snd)))⟩

omit [Fintype I] [Fintype E] in
theorem crossed_monomial (q : E → XY.Charge I) (s d : Fin 3 → E → ℝ)
    {F : C(Fin 3 × ((I → Circle) × (I → Circle)),ℂ)}
    (hF : F ∈ Submonoid.closure (Set.range (crossed q s d))) :
    ∃ Q : (E → ℝ) → C(I → Circle,ℂ), (∀ a x, conj (Q a x) = Q a x⁻¹) ∧
      ∀ z, F z = Q (s z.1) z.2.1 * Q (d z.1) z.2.2 := by
  induction hF using Submonoid.closure_induction with
  | mem F hF =>
    obtain ⟨e,rfl⟩ := hF
    exact ⟨fun a => ⟨shifted (q e) (a e),(continuous_shifted (q e)).comp
      (continuous_const.prodMk continuous_id)⟩,fun a x => conj_shifted _ _ _,fun z => rfl⟩
  | one => exact ⟨fun _ => 1,by simp,by simp⟩
  | mul F G _ _ hF hG =>
    obtain ⟨Q,hQ,hF⟩ := hF
    obtain ⟨R,hR,hG⟩ := hG
    refine ⟨fun a => Q a * R a,fun a x => by simp [hQ, hR],fun z => ?_⟩
    rw [ContinuousMap.mul_apply, hF, hG]
    simp only [ContinuousMap.mul_apply]
    ring

theorem real_integral {Q : C(I → Circle,ℂ)} (hQ : ∀ x, conj (Q x) = Q x⁻¹) :
    ∃ r : ℝ, (∫ x, Q x ∂XY.product I) = r := by
  refine ⟨(∫ x, Q x ∂XY.product I).re,(Complex.conj_eq_iff_re.mp ?_).symm⟩
  rw [← integral_conj]
  simp only [hQ]
  exact integral_inv_eq_self (fun x => Q x) (XY.product I)

theorem crossed_gram (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : E → ℝ) :
    (⟨fun z : Fin 3 × ((I → Circle) × (I → Circle)) => Complex.exp (∑ e : E,
      ((2 * A e : ℝ) : ℂ) * crossed q ![a,a,0] ![a,0,0] e z), by fun_prop⟩ :
        C(Fin 3 × ((I → Circle) × (I → Circle)),ℂ)) ∈
          gramCone ((XY.product I).prod (XY.product I)) := by
  refine exp_mem (S := Set.range (crossed q ![a,a,0] ![a,0,0])) (gramCone _)
    (isClosed_gramCone _) ?_ Finset.univ (fun e => 2 * A e)
      (fun e => mul_nonneg zero_le_two (hA e)) _ (fun e => ⟨e,rfl⟩)
  intro F hF r hr
  obtain ⟨Q,hQ,hF⟩ := crossed_monomial q _ _ hF
  obtain ⟨m,hm⟩ := real_integral (hQ a)
  obtain ⟨n,hn⟩ := real_integral (hQ 0)
  have hv (k : Fin 3) (b c : E → ℝ) (hb : ![a,a,0] k = b) (hc : ![a,0,0] k = c) :
      reading ((XY.product I).prod (XY.product I)) ((r:ℂ) • F) k =
        r * ((∫ x, Q b x ∂XY.product I) * ∫ y, Q c y ∂XY.product I) := by
    rw [reading, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hF]
    rw [hb, hc]
  have h0 := hv 0 a a rfl rfl
  have h1 := hv 1 a 0 rfl rfl
  have h2 := hv 2 0 0 rfl rfl
  rw [hm] at h0
  rw [hm, hn] at h1
  rw [hn] at h2
  simp only [← Complex.ofReal_mul] at h0 h1 h2
  refine ⟨fun k => ?_,fun s t => ?_⟩
  · fin_cases k
    · exact (congrArg Complex.im h0).trans (Complex.ofReal_im _)
    · exact (congrArg Complex.im h1).trans (Complex.ofReal_im _)
    · exact (congrArg Complex.im h2).trans (Complex.ofReal_im _)
  · rw [h0, h1, h2]
    simp only [Complex.ofReal_re]
    refine (mul_nonneg hr (sq_nonneg (s * m + t * n))).trans_eq ?_
    ring

theorem integral_double (q : E → XY.Charge I) (A b c : E → ℝ) :
    (∫ z : (I → Circle) × (I → Circle), tableWeight q A b (z.1/z.2) *
      tableWeight q A c (z.1*z.2) ∂(XY.product I).prod (XY.product I)) =
        tablePartition q A b * tablePartition q A c := by
  let ρ := (XY.product I).prod (XY.product I)
  let K (z : (I → Circle) × (I → Circle)) := tableWeight q A b z.1 * tableWeight q A c z.2
  have hK : Continuous K := ((continuous_tableWeight q A b).comp continuous_fst).mul
    ((continuous_tableWeight q A c).comp continuous_snd)
  have hd := XY.doubleAngles_preserving I
  have he : (∫ z, K (XY.doubleAngles I z) ∂ρ) = ∫ z, K z ∂ρ := by
    rw [← integral_map hd.aemeasurable hK.aestronglyMeasurable, hd.map_eq]
  exact he.trans (integral_prod_mul _ _)

/-- Doubling a table of imaginary angles. -/
theorem tablePartition_double (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (a : E → ℝ) :
    (tablePartition q A a).re^4 ≤
      XY.partition q A 1 ^ 3 * (tablePartition q A (fun e => 2 * a e)).re := by
  have hg := crossed_gram q hA a
  have hr (k : Fin 3) (b c : E → ℝ) (hb : ∀ e, ![a,a,0] k e - ![a,0,0] k e = b e)
      (hc : ∀ e, ![a,a,0] k e + ![a,0,0] k e = c e) :
      reading ((XY.product I).prod (XY.product I))
        (⟨fun z : Fin 3 × ((I → Circle) × (I → Circle)) => Complex.exp (∑ e : E,
          ((2 * A e : ℝ) : ℂ) * crossed q ![a,a,0] ![a,0,0] e z), by fun_prop⟩ :
            C(Fin 3 × ((I → Circle) × (I → Circle)),ℂ)) k =
              tablePartition q A b * tablePartition q A c := by
    rw [← integral_double, reading]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ContinuousMap.coe_mk, tableWeight, ← Complex.exp_add, ← Finset.sum_add_distrib,
      ← mul_add]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    rw [← hb e, ← hc e, shifted_add]
    simp only [crossed, ContinuousMap.coe_mk]
    push_cast
    ring
  have h0 := hr 0 0 (fun e => 2 * a e) (fun e => sub_self (a e)) (fun e => (two_mul (a e)).symm)
  have h1 := hr 1 a a (fun e => sub_zero (a e)) (fun e => add_zero (a e))
  have h2 := hr 2 0 0 (fun e => sub_zero 0) (fun e => add_zero 0)
  have hq := (gramCone_sq_le hg).2.2
  have hi (b : E → ℝ) : tablePartition q A b = ((tablePartition q A b).re : ℂ) :=
    Complex.ext rfl (tablePartition_im q hA b)
  rw [h0, h1, h2, tablePartition_zero, hi a, hi (fun e => 2 * a e)] at hq
  simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hq
  have hp := XY.partition_pos q A 1
  calc
    _ = ((tablePartition q A a).re * (tablePartition q A a).re)^2 := by ring
    _ ≤ _ := hq
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
