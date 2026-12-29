module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Continuation
public import UniqueCFT.Conformal.Pressure.Cost.Heat
import Mathlib.Tactic.Positivity

/-! The heat of the time translation, its conjugate and the dilation form a
semigroup. The exchange relation remains true when one time is zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Modular UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pressure
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain (TubeAxis UpperBound vertical)
open Complex Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Heat, conjugate heat and dilation with their exchange relation. -/
structure Heats (J : Conjugation E) (l : Flow (Motion E)) (p : ℝ → E →L[ℂ] E) : Prop where
  zero : ∀ x, p 0 x = x
  add : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ x, p (a + b) x = p a (p b x)
  contract : ∀ a, 0 ≤ a → ∀ x, ‖p a x‖ ≤ ‖x‖
  symmetric : ∀ a, 0 ≤ a → ∀ x y, ⟪x, p a y⟫_ℂ = ⟪p a x, y⟫_ℂ
  strong : ∀ x, Tendsto (fun a => p a x) (𝓝[>] 0) (𝓝 x)
  scale : ∀ t a, 0 ≤ a → ∀ x, l t (p a x) = p (Real.exp t * a) (l t x)
  flip : ∀ t x, J.act (l t (J.act x)) = l (-t) x
  dilation : ∀ x, Continuous fun t => l t x
  exchange : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ x, p a (J.push (p b) x) =
    l (Real.log (1 + a * b)) (J.push (p b) (p a (l (Real.log (1 + a * b)) x)))

private theorem reflected {F : ℂ → ℂ} {r : ℝ} (h : UpperBound F r) :
    UpperBound (fun z => conj (F (-conj z))) r := by
  constructor
  · intro z hz
    have hn : 0 < (-conj z).im := by simpa using! hz
    have hd := h.hol.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hn)
    have hd' : DifferentiableAt ℂ (fun w => F (-w)) (conj z) :=
      hd.comp (conj z) differentiableAt_id.neg
    simpa only [Function.comp_def, conj_conj] using hd'.conj_conj.differentiableWithinAt
      (s := {w : ℂ | 0 < w.im})
  · exact continuous_star.comp_continuousOn
      (h.cont.comp (continuous_star.neg.continuousOn)
        (fun _ hz => by simpa only [Set.mem_ofPred_eq, neg_im, star_def, conj_im, neg_neg] using hz))
  · intro z hz
    rw [norm_conj]
    exact h.bound _ (by simpa using hz)

private theorem coefficient (A : TubeAxis E) (x y : E) :
    UpperBound (fun z => ⟪x, A.act z y⟫_ℂ) (‖x‖ * ‖y‖) where
  hol := (innerSL ℂ x).differentiable.comp_differentiableOn (A.upper y).hol
  cont := (innerSL ℂ x).continuous.comp_continuousOn (A.upper y).cont
  bound _ hz := (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.contract hz y) (norm_nonneg _))

/-- The continuation of the conjugate group is conjugate heat. -/
theorem push_heat {J : Conjugation E} {u : Flow (Motion E)} {A B : TubeAxis E}
    (hA : ∀ (t : ℝ) x, A.act t x = turn J (u (-t)) x) (hB : ∀ (t : ℝ) x, B.act t x = u t x)
    {b : ℝ} (hb : 0 ≤ b) (x : E) : A.act (b * I) x = J.push (heat B b) x := by
  refine ext_inner_left ℂ fun y => ?_
  have he (t : ℝ) : ⟪y, A.act t x⟫_ℂ = conj ⟪J.act y, B.act (-conj (t : ℂ)) (J.act x)⟫_ℂ := by
    rw [conj_ofReal, ← ofReal_neg, hA, hB, turn_apply, inner_conj_symm]
    conv_lhs => rw [← J.twice y]
    exact J.inner_eq _ _
  have hz := (coefficient A y x).unique (reflected (coefficient B (J.act y) (J.act x))) he
    (z := b * I) (by simpa using hb)
  rw [hz, show -conj ((b : ℂ) * I) = b * I by simp, inner_conj_symm, J.push_apply]
  conv_rhs => rw [← J.twice y]
  exact (J.inner_eq _ _).symm

variable [CompleteSpace E] {Ω : E} {J : Conjugation E} {l u : Flow (Motion E)}
    {S : StandardSubspace E} {B : TubeAxis E}

theorem Exchanges.heats (h : Exchanges Ω J l u) (hS : ∀ t x, l t x = motion S t x)
    (hB : ∀ (t : ℝ) x, B.act t x = u t x) : Heats J l (heat B) := by
  obtain ⟨A, hA⟩ := h.axis
  have hz := heat_zero hB
  refine ⟨hz, fun a b ha hb => heat_add hB ha hb, fun a ha => heat_contract ha,
    fun a ha => heat_inner hB ha, fun x => ?_, fun t a ha x => ?_, fun t x => ?_, fun x => ?_,
    fun a b ha hb x => ?_⟩
  · have hc := (B.upper x).cont 0 (by simp : (0 : ℂ) ∈ {z : ℂ | 0 ≤ z.im})
    have hv : Tendsto (fun a : ℝ => vertical a) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Continuous fun a : ℝ => vertical a := by unfold vertical; fun_prop
        simpa [vertical] using this.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with a ha
        simpa using (show 0 < a from ha).le
    have he := hc.tendsto.comp hv
    rwa [show B.act 0 x = x from by simpa using hB 0 x |>.trans (by rw [u.zero]; rfl)] at he
  · have he := (B.upper x).map (l t).toContinuousLinearEquiv.toContinuousLinearMap
      (fun y => ((l t).norm_map y).le) |>.unique ((B.upper (l t x)).scale (Real.exp_pos t))
      (fun s => ?_) (by simpa using ha : 0 ≤ (vertical a).im)
    · change l t (B.act _ x) = B.act _ _ at he
      rw [heat, he, heat]
      congr 2
      simp only [vertical, ofReal_mul]
      ring
    · change l t (B.act s x) = B.act (Real.exp t * s) (l t x)
      rw [← ofReal_mul, hB, hB]
      exact DFunLike.congr_fun (h.scale t s) x
  · exact DFunLike.congr_fun (h.flip t) x
  · simp only [hS]
    exact motion_continuous S x
  · rcases ha.eq_or_lt with rfl | ha
    · rw [zero_mul, add_zero, Real.log_one, l.zero, hz]
      change _ = J.push _ (heat B 0 x)
      rw [hz]
    rcases hb.eq_or_lt with rfl | hb
    · have hp (y : E) : J.push (heat B 0) y = y := by rw [J.push_apply, hz, J.twice]
      rw [mul_zero, add_zero, Real.log_one, l.zero, hp]
      exact (hp _).symm
    rw [← push_heat hA hB hb.le, ← push_heat hA hB hb.le]
    exact heat_exchange h hS hA hB ha hb x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
