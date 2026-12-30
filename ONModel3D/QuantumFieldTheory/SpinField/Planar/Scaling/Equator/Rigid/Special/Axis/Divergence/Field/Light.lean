module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Heat
public import UniqueCFT.Conformal.Domain.Tube
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.ComplexAnalytic
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Ring

/-! Two lightlike semigroups with a common clock make the plane translations
smooth in the operator norm after heat. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Set Filter Complex
open Probe (Clock)
open Local (cool)
open UniqueCFT.Diamond.Domain (UpperBound TubeAxis)
open scoped ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A strongly holomorphic family of contractions is holomorphic in norm. -/
theorem norm_holomorphic {A : ℂ → E →L[ℂ] E} (hb : ∀ z : ℂ, 0 ≤ z.im → ∀ x, ‖A z x‖ ≤ ‖x‖)
    (hA : ∀ x, DifferentiableOn ℂ (fun z => A z x) {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ A {z : ℂ | 0 < z.im} := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  apply Critical.Reconstruction.differentiable_operator_of_matrix ho A
  · intro z hz
    obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun w => (2/r) * dist w z) (𝓝 z) (𝓝 0) := by
      simpa using ((continuous_id.dist (continuous_const (y := z))).tendsto z).const_mul (2/r)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    rw [dist_eq_norm_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have he : MapsTo (fun u => A u x) (Metric.ball z r) (Metric.closedBall (A z x) (2*‖x‖)) := by
      intro u hu'
      rw [Metric.mem_closedBall,dist_eq_norm_sub,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb u (le_of_lt (hu hu')) x) (hb z (le_of_lt hz) x))
    rw [sub_apply,← dist_eq_norm_sub]
    refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hA x).mono hu) he hw).trans_eq ?_
    ring
  intro x y
  exact (innerSL ℂ x).differentiable.comp_differentiableOn (hA y)

omit [CompleteSpace E] in
/-- Bounded holomorphic functions on the upper half plane are fixed by
their values on the real line. -/
theorem upper_ext {F G : ℂ → E} {B B' : ℝ} (hF : UpperBound F B) (hG : UpperBound G B')
    (h : ∀ s : ℝ, F s = G s) {z : ℂ} (hz : 0 ≤ z.im) : F z = G z := by
  let f (w : ℂ) := F (I*w) - G (I*w)
  have him (w : ℂ) : (I*w).im = w.re := by simp
  have hb (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ B + B' :=
    (norm_sub_le _ _).trans (add_le_add (hF.bound _ (by rwa [him])) (hG.bound _ (by rwa [him])))
  have hd : DiffContOnCl ℂ f {w | 0 < w.re} := by
    refine ⟨?_,?_⟩
    · exact (hF.hol.comp (by fun_prop) fun w hw => by simpa [him] using hw).sub
        (hG.hol.comp (by fun_prop) fun w hw => by simpa [him] using hw)
    · rw [closure_setOfPred_lt_re]
      exact (hF.cont.comp (by fun_prop) fun w hw => by simpa [him] using hw).sub
        (hG.cont.comp (by fun_prop) fun w hw => by simpa [him] using hw)
  have h₀ := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := 0) (z := -I*z) hd
    ⟨1,by norm_num,0,?_⟩ ?_ ?_ (by simpa using hz)
  · have he : I*(-I*z) = z := by rw [← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
    have h₁ : f (-I*z) = 0 := norm_le_zero_iff.mp h₀
    simp only [f,he] at h₁
    exact sub_eq_zero.mp h₁
  · refine Asymptotics.IsBigO.of_bound (B+B') ?_
    refine (eventually_inf_principal.mpr (.of_forall fun w hw => ?_))
    simpa using hb w (le_of_lt hw)
  · exact isBoundedUnder_of_eventually_le (a := B+B')
      ((eventually_ge_atTop 0).mono fun x hx => hb x (by simpa using hx))
  · intro x
    have he : I*((x:ℂ)*I) = ((-x:ℝ):ℂ) := by push_cast; rw [mul_left_comm,I_mul_I]; ring
    simp only [f,he,h,sub_self,norm_zero,le_refl]

variable {C : ℂ → E →L[ℂ] E} {Ω : E} {L : ℝ → E →L[ℂ] E}

private theorem clock_upper (h : Clock C Ω) (x : E) : UpperBound (fun z => C z x) ‖x‖ where
  hol := h.orbit x
  cont := h.strong x
  bound z hz := ((C z).le_of_opNorm_le (h.bound hz) x).trans_eq (one_mul _)

/-- The product of two contraction families on the upper half plane. -/
private theorem product_upper (A B : TubeAxis E) (x : E) :
    UpperBound (fun z => A.act z (B.act z x)) ‖x‖ where
  hol := by
    have hA := norm_holomorphic (fun z hz x => A.contract hz x) fun x => (A.upper x).hol
    exact fun z hz => (hA z hz).clm_apply ((B.upper x).hol z hz)
  cont := by
    intro z hz
    rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
    have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp ((B.upper x).cont z hz)
    have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp ((A.upper (B.act z x)).cont z hz)
    have h₃ := h₁.add h₂
    rw [add_zero] at h₃
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h₃
    filter_upwards [self_mem_nhdsWithin] with w hw
    have he : A.act w (B.act w x) - A.act z (B.act z x) =
        A.act w (B.act w x - B.act z x) + (A.act w (B.act z x) - A.act z (B.act z x)) := by
      rw [map_sub]; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (A.contract hw _) le_rfl)
  bound z hz := (A.contract hz _).trans (B.contract hz x)

omit [CompleteSpace E] in
private theorem real_shift {F : ℂ → E} {B : ℝ} (hF : UpperBound F B) (a : ℝ) :
    UpperBound (fun z => F (z+a)) B where
  hol := hF.hol.comp (by fun_prop) fun z hz => by simpa using hz
  cont := hF.cont.comp (by fun_prop) fun z hz => by simpa using hz
  bound z hz := hF.bound _ (by simpa using hz)

private theorem line_smooth (A : TubeAxis E) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ fun s : ℝ => A.act (((c*s:ℝ):ℂ) + (d:ℂ)*I) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hA := ((norm_holomorphic (fun z hz x => A.contract hz x) fun x => (A.upper x).hol).contDiffOn
    (n := ∞) ho).restrict_scalars ℝ
  have hr : ContDiff ℝ ∞ fun s : ℝ => ((c*s:ℝ):ℂ) + (d:ℂ)*I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).add contDiff_const
  refine contDiffOn_univ.mp (hA.comp hr.contDiffOn fun s _ => ?_)
  simpa using hd

/-- A one-parameter group of translations with lightlike energy bounds on
both sides is smooth in norm after heat. -/
theorem shift_smooth (h : Clock C Ω) (hadd : ∀ a b, L (a+b) = L a * L b) (hzero : L 0 = 1)
    (hc : ∀ a : ℝ, ∀ z : ℂ, 0 ≤ z.im → Commute (L a) (C z))
    (A B : TubeAxis E) (hA : ∀ s : ℝ, A.act s = L (s/2) * C ((s/2:ℝ):ℂ))
    (hB : ∀ s : ℝ, B.act s = L (-(s/2)) * C ((s/2:ℝ):ℂ)) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ fun s : ℝ => L s * cool C d := by
  have hm (a b s r : ℝ) : L a * C s * (L b * C r) = L (a+b) * C ((s+r:ℝ):ℂ) := by
    rw [Complex.ofReal_add,h.add (by simp) (by simp),hadd,mul_assoc,← mul_assoc (C s),
      ← (hc b s (by simp)).eq]
    simp only [mul_assoc]
  have hAadd (a b : ℝ) : A.act ((a+b:ℝ):ℂ) = A.act b * A.act a := by
    rw [hA,hA,hA,hm,← add_div,add_comm b]
  have hBadd (a b : ℝ) : B.act ((a+b:ℝ):ℂ) = B.act a * B.act b := by
    rw [hB,hB,hB,hm,← neg_add,← add_div]
  have hAB (a : ℝ) : A.act a * B.act a = C a := by
    rw [hA,hB,hm,add_neg_cancel,hzero,one_mul,add_halves]
  have hi : 0 ≤ ((d:ℂ)*I).im := by simpa using hd.le
  have hprod : A.act ((d:ℂ)*I) * B.act ((d:ℂ)*I) = C ((d:ℂ)*I) := by
    ext x
    exact upper_ext (product_upper A B x) (clock_upper h x)
      (fun s => DFunLike.congr_fun (hAB s) x) hi
  have hAs (a : ℝ) : A.act ((a:ℂ)+(d:ℂ)*I) = A.act a * A.act ((d:ℂ)*I) := by
    ext x
    rw [add_comm]
    refine upper_ext (real_shift (A.upper x) a) ((A.upper x).map (A.act a) fun y => A.contract (by simp) y)
      (fun s => ?_) hi
    have := DFunLike.congr_fun (hAadd s a) x
    rwa [Complex.ofReal_add] at this
  have hBs (a : ℝ) : B.act ((a:ℂ)+(d:ℂ)*I) = B.act ((d:ℂ)*I) * B.act a := by
    ext x
    rw [add_comm]
    refine upper_ext (real_shift (B.upper x) a) (B.upper (B.act a x)) (fun s => ?_) hi
    have := DFunLike.congr_fun (hBadd s a) x
    rwa [Complex.ofReal_add] at this
  have he (s : ℝ) : L s * cool C d = A.act (((1*s:ℝ):ℂ)+(d:ℂ)*I) * B.act (((-1*s:ℝ):ℂ)+(d:ℂ)*I) := by
    have hcomm : Commute (C ((d:ℂ)*I)) (B.act ((-1*s:ℝ):ℂ)) := by
      rw [hB]
      refine ((hc _ _ hi).symm).mul_right ?_
      change _ * _ = _ * _
      rw [← h.add hi (by simp),← h.add (by simp) hi,add_comm]
    rw [hAs,hBs,mul_assoc,← mul_assoc (A.act ((d:ℂ)*I)),hprod,hcomm.eq,← mul_assoc,hA,hB,hm]
    have h₁ : 1*s/2 + -(-1*s/2) = s := by ring
    have h₂ : 1*s/2 + -1*s/2 = 0 := by ring
    rw [h₁,h₂,Complex.ofReal_zero,h.zero,mul_one]
    rfl
  simp only [he]
  exact (line_smooth A 1 hd).mul (line_smooth B (-1) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
