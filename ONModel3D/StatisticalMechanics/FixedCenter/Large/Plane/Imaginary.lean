module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Exponential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gram
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! Circle systems with the angle on each edge moved by an imaginary amount.
In the Fourier expansion each edge gives a positive exponential of its integer
flow. Hence the integral is real, even and logarithmically convex in the table,
and smallest at the zero table, continuity/density-energy.md, lines 122–140. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory PhaseDiagram
open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E]

/-- One edge, with the angle moved by `i a`. -/
def shifted (p : XY.Charge I) (a : ℝ) (x : I → Circle) : ℂ :=
  (Real.cosh a * XY.re (p x) : ℝ) - Complex.I * (Real.sinh a * XY.im (p x) : ℝ)

omit [Fintype I] in
theorem shifted_eq (p : XY.Charge I) (a : ℝ) (x : I → Circle) :
    shifted p a x = (1/2 : ℝ) * ((Real.exp (-a) : ℂ) * (p x : ℂ)) +
      (1/2 : ℝ) * ((Real.exp a : ℂ) * conj (p x : ℂ)) := by
  apply Complex.ext
  · simp only [shifted, XY.re, XY.im, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im, Real.cosh_eq]
    ring
  · simp only [shifted, XY.re, XY.im, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im, Real.sinh_eq]
    ring

omit [Fintype I] in
theorem continuous_shifted (p : XY.Charge I) :
    Continuous (fun z : ℝ × (I → Circle) => shifted p z.1 z.2) := by
  have hp : Continuous (fun z : ℝ × (I → Circle) => p z.2) := (map_continuous p).comp continuous_snd
  exact (Complex.continuous_ofReal.comp ((Real.continuous_cosh.comp continuous_fst).mul
    (XY.continuous_re.comp hp))).sub (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_sinh.comp continuous_fst).mul (XY.continuous_im.comp hp))))

omit [Fintype I] in
theorem shifted_inv (p : XY.Charge I) (a : ℝ) (x : I → Circle) :
    shifted p a x⁻¹ = shifted p (-a) x := by
  simp [shifted, XY.re, XY.im]

omit [Fintype I] in
theorem conj_shifted (p : XY.Charge I) (a : ℝ) (x : I → Circle) :
    conj (shifted p a x) = shifted p a x⁻¹ := by
  apply Complex.ext <;> simp [shifted, XY.re, XY.im]

/-- The weight of a table of imaginary angles. -/
def tableWeight (q : E → XY.Charge I) (A a : E → ℝ) (x : I → Circle) : ℂ :=
  Complex.exp (∑ e, (A e : ℂ) * shifted (q e) (a e) x)

/-- The integral of the weight. -/
def tablePartition (q : E → XY.Charge I) (A a : E → ℝ) : ℂ :=
  ∫ x, tableWeight q A a x ∂XY.product I

omit [Fintype I] in
theorem continuous_tableWeight (q : E → XY.Charge I) (A a : E → ℝ) :
    Continuous (tableWeight q A a) :=
  (continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_shifted (q e)).comp (continuous_const.prodMk continuous_id))).cexp

theorem tablePartition_neg (q : E → XY.Charge I) (A a : E → ℝ) :
    tablePartition q A (-a) = tablePartition q A a := by
  rw [tablePartition, tablePartition, ← integral_inv_eq_self (tableWeight q A a)]
  simp only [tableWeight, shifted_inv, Pi.neg_apply]

theorem tablePartition_zero (q : E → XY.Charge I) (A : E → ℝ) :
    tablePartition q A 0 = (XY.partition q A 1 : ℂ) := by
  rw [XY.partition, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [tableWeight, shifted, XY.angleWeight]

/-- The integral of a character is zero or one. -/
theorem integral_character (p : XY.Charge I) :
    ∃ r : ℝ, 0 ≤ r ∧ (∫ x, (p x : ℂ) ∂XY.product I) = r := by
  by_cases hp : ∀ x, p x = 1
  · exact ⟨1,zero_le_one,by simp [hp]⟩
  · obtain ⟨y,hy⟩ := not_forall.mp hp
    refine ⟨0,le_rfl,?_⟩
    have h := integral_mul_left_eq_self (μ := XY.product I) (fun x => (p x : ℂ)) y
    simp only [map_mul, Circle.coe_mul, integral_const_mul] at h
    have h' : ((p y : ℂ) - 1) * ∫ x, (p x : ℂ) ∂XY.product I = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    rw [Complex.ofReal_zero]
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr fun h => hy (Circle.ext h))

/-- The two exponentials of one edge for three tables. -/
def exponentialPair (q : E → XY.Charge I) (b : Fin 3 → E → ℝ) (t : E × Bool) :
    C(Fin 3 × (I → Circle),ℂ) :=
  ⟨fun y => if t.2 then (Real.exp (-b y.1 t.1) : ℂ) * (q t.1 y.2 : ℂ)
    else (Real.exp (b y.1 t.1) : ℂ) * conj (q t.1 y.2 : ℂ), by
    have hb : Continuous (fun y : Fin 3 × (I → Circle) => b y.1 t.1) :=
      (continuous_of_discreteTopology (f := fun k : Fin 3 => b k t.1)).comp continuous_fst
    have hq : Continuous (fun y : Fin 3 × (I → Circle) => (q t.1 y.2 : ℂ)) :=
      continuous_subtypeVal.comp ((map_continuous (q t.1)).comp continuous_snd)
    split
    · exact (Complex.continuous_ofReal.comp hb.neg.rexp).mul hq
    · exact (Complex.continuous_ofReal.comp hb.rexp).mul (Complex.continuous_conj.comp hq)⟩

omit [Fintype I] [Fintype E] in
theorem exponentialPair_monomial (q : E → XY.Charge I) {b : Fin 3 → E → ℝ}
    (hb : ∀ e, 2 * b 1 e = b 0 e + b 2 e) {F : C(Fin 3 × (I → Circle),ℂ)}
    (hF : F ∈ Submonoid.closure (Set.range (exponentialPair q b))) :
    ∃ (l : Fin 3 → ℝ) (p : XY.Charge I), 2 * l 1 = l 0 + l 2 ∧
      ∀ y, F y = (Real.exp (l y.1) : ℂ) * (p y.2 : ℂ) := by
  induction hF using Submonoid.closure_induction with
  | mem F hF =>
    obtain ⟨⟨e,s⟩,rfl⟩ := hF
    cases s
    · refine ⟨fun k => b k e,(q e)⁻¹,hb e,fun y => ?_⟩
      change _ = (Real.exp (b y.1 e) : ℂ) * (((q e y.2)⁻¹ : Circle) : ℂ)
      rw [Circle.coe_inv_eq_conj]
      rfl
    · exact ⟨fun k => -b k e,q e,by linarith only [hb e],fun y => rfl⟩
  | one => exact ⟨0,1,by simp,fun y => by simp⟩
  | mul F G _ _ hF hG =>
    obtain ⟨l,p,hl,hF⟩ := hF
    obtain ⟨m,r,hm,hG⟩ := hG
    refine ⟨l+m,p*r,by simp only [Pi.add_apply]; linarith only [hl,hm],fun y => ?_⟩
    rw [ContinuousMap.mul_apply, hF, hG]
    simp only [Pi.add_apply, Real.exp_add, Complex.ofReal_mul]
    change _ = _ * ((p y.2 * r y.2 : Circle) : ℂ)
    rw [Circle.coe_mul]
    ring

theorem tablePartition_gram (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    {b : Fin 3 → E → ℝ} (hb : ∀ e, 2 * b 1 e = b 0 e + b 2 e) :
    (⟨fun y : Fin 3 × (I → Circle) => Complex.exp (∑ t : E × Bool,
      ((A t.1 / 2 : ℝ) : ℂ) * exponentialPair q b t y), by fun_prop⟩ :
        C(Fin 3 × (I → Circle),ℂ)) ∈ gramCone (XY.product I) := by
  refine exp_mem (S := Set.range (exponentialPair q b)) (gramCone (XY.product I))
    (isClosed_gramCone _) ?_ Finset.univ (fun t : E × Bool => A t.1 / 2)
      (fun t => div_nonneg (hA _) zero_le_two) (exponentialPair q b) (fun t => ⟨t,rfl⟩)
  intro F hF r hr
  obtain ⟨l,p,hl,hF⟩ := exponentialPair_monomial q hb hF
  obtain ⟨c,hc,hp⟩ := integral_character p
  have hv (k : Fin 3) : reading (XY.product I) ((r:ℂ) • F) k =
      ((r * (Real.exp (l k) * c) : ℝ) : ℂ) := by
    simp only [reading, ContinuousMap.smul_apply, hF, smul_eq_mul, integral_const_mul, hp]
    push_cast
    ring
  refine ⟨fun k => by rw [hv, Complex.ofReal_im],fun s t => ?_⟩
  simp only [hv, Complex.ofReal_re]
  have h1 : Real.exp (l 1) = Real.exp (l 0 / 2) * Real.exp (l 2 / 2) := by
    rw [← Real.exp_add]
    exact congrArg _ (by linarith only [hl])
  have h0 : Real.exp (l 0) = Real.exp (l 0 / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    exact congrArg _ (by push_cast; ring)
  have h2 : Real.exp (l 2) = Real.exp (l 2 / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    exact congrArg _ (by push_cast; ring)
  rw [h0, h1, h2]
  refine (mul_nonneg (mul_nonneg hr hc) (sq_nonneg
    (s * Real.exp (l 0 / 2) + t * Real.exp (l 2 / 2)))).trans_eq ?_
  ring

omit [Fintype I] in
theorem tableWeight_eq (q : E → XY.Charge I) (A : E → ℝ) (b : Fin 3 → E → ℝ) (k : Fin 3)
    (x : I → Circle) :
    tableWeight q A (b k) x = Complex.exp (∑ t : E × Bool,
      ((A t.1 / 2 : ℝ) : ℂ) * exponentialPair q b t (k,x)) := by
  rw [tableWeight, Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [Fintype.sum_bool, shifted_eq]
  simp only [exponentialPair, ContinuousMap.coe_mk, ite_true, Bool.false_eq_true, ite_false]
  push_cast
  ring

/-- The integral is real, and logarithmically convex at midpoints. -/
theorem tablePartition_convex (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    (a c : E → ℝ) :
    (tablePartition q A a).im = 0 ∧ 0 ≤ (tablePartition q A a).re ∧
      (tablePartition q A (fun e => (a e + c e) / 2)).re^2 ≤
        (tablePartition q A a).re * (tablePartition q A c).re := by
  let b : Fin 3 → E → ℝ := ![a,fun e => (a e + c e) / 2,c]
  have hb (e : E) : 2 * b 1 e = b 0 e + b 2 e := by
    change 2 * ((a e + c e) / 2) = a e + c e
    ring
  have hg := tablePartition_gram q hA hb
  have hr (k : Fin 3) : reading (XY.product I) (⟨fun y : Fin 3 × (I → Circle) =>
      Complex.exp (∑ t : E × Bool, ((A t.1 / 2 : ℝ) : ℂ) * exponentialPair q b t y),
        by fun_prop⟩ : C(Fin 3 × (I → Circle),ℂ)) k = tablePartition q A (b k) :=
    integral_congr_ae (ae_of_all _ fun x => (tableWeight_eq q A b k x).symm)
  have hi := hg.1 0
  have hq := gramCone_sq_le hg
  rw [hr] at hi
  simp only [hr] at hq
  exact ⟨hi,hq.1,hq.2.2⟩

theorem tablePartition_im (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : E → ℝ) :
    (tablePartition q A a).im = 0 := (tablePartition_convex q hA a a).1

/-- The integral is smallest at the zero table. -/
theorem partition_le_table (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (a : E → ℝ) :
    XY.partition q A 1 ≤ (tablePartition q A a).re := by
  obtain ⟨_,h0,h⟩ := tablePartition_convex q hA a (-a)
  have hz : (fun e => (a e + (-a) e) / 2) = (0 : E → ℝ) := by
    funext e
    simp
  rw [hz, tablePartition_neg, tablePartition_zero, Complex.ofReal_re, ← sq] at h
  exact (pow_le_pow_iff_left₀ (XY.partition_pos _ _ _).le h0 two_ne_zero).mp h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
