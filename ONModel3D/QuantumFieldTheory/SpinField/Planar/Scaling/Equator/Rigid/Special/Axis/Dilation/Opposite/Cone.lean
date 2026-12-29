module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Local
public import UniqueCFT.Conformal.Modular.Borchers
import UniqueCFT.Analysis.Modular.Complement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The modular group of the future cone and the inverse modular group of
the past cone rescale the time translations by the same factor. The
relation extends to complex times in the upper half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open UniqueCFT.Modular.Table (translation translate_eq)
open Complex Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ s r t : ℝ} {x x₁ x₂ v : E}

theorem time_shift (p : Point) (t : ℝ) : time (p + t • unit) = time p + t := by
  simp [time, unit]
  ring

theorem position_shift (p : Point) (t : ℝ) : position (p + t • unit) = position p := by
  apply Complex.ext
  · simp [position, unit]
  · simp [position, unit]
    ring

theorem forward_open : IsOpen forward :=
  isOpen_lt (f := fun p : Point => ‖position p‖) (by fun_prop) (by fun_prop)

theorem backward_open : IsOpen backward :=
  isOpen_lt (f := fun p : Point => ‖position p‖) (by fun_prop) (by fun_prop)

theorem forward_shift (ht : 0 ≤ t) : (fun p => p + t • unit) '' forward ⊆ forward := by
  rintro _ ⟨p,hp,rfl⟩
  change ‖position (p + t • unit)‖ < time (p + t • unit)
  rw [position_shift, time_shift]
  exact (show ‖position p‖ < time p from hp).trans_le (le_add_of_nonneg_right ht)

theorem backward_shift (ht : 0 ≤ t) : (fun p => p + (-t) • unit) '' backward ⊆ backward := by
  rintro _ ⟨p,hp,rfl⟩
  change ‖position (p + (-t) • unit)‖ < -time (p + (-t) • unit)
  rw [position_shift, time_shift]
  linarith [show ‖position p‖ < -time p from hp]

theorem core_forward (ht : ρ ≤ t) : (fun p => p + t • unit) '' core ρ ⊆ forward := by
  rintro _ ⟨p,hp,rfl⟩
  change ‖position (p + t • unit)‖ < time (p + t • unit)
  rw [position_shift, time_shift]
  linarith [show ‖position p‖ + |time p| < ρ from hp, neg_abs_le (time p)]

theorem core_backward (ht : t ≤ -ρ) : (fun p => p + t • unit) '' core ρ ⊆ backward := by
  rintro _ ⟨p,hp,rfl⟩
  change ‖position (p + t • unit)‖ < -time (p + t • unit)
  rw [position_shift, time_shift]
  linarith [show ‖position p‖ + |time p| < ρ from hp, le_abs_self (time p)]

theorem ball_core (s r : ℝ) : ball s r ⊆ core (r + |s|) := by
  rintro _ ⟨p,hp,rfl⟩
  change ‖position (p + s • unit)‖ + |time (p + s • unit)| < _
  rw [position_shift, time_shift]
  linarith [show ‖position p‖ + |time p| < r from hp, abs_add_le (time p) s]

private def ray (T : Translation E) : Flow (Motion E) where
  atTime t := translation T (t • unit)
  add s t := by
    apply LinearIsometryEquiv.ext
    intro x
    change T.op ((s+t) • unit) x = (T.op (s • unit) * T.op (t • unit)) x
    rw [add_smul, T.add]

private theorem scale {M : VonNeumannAlgebra E} (S : Space G T R) (h : StandardAt M G.vacuum)
    (hi : ∀ t : ℝ, 0 ≤ t → conjugate (translation T (t • unit)) M ≤ M) (r t : ℝ) (x : E) :
    motion (standard h.1 h.2) r ((along T unit).U t x) =
      (along T unit).U (Real.exp r * t) (motion (standard h.1 h.2) r x) := by
  have he (t : ℝ) (x : E) : S.clock.act t x = ray T t x :=
    DFunLike.congr_fun (S.clock_continues t) x
  have hs := borchers_scale h.1 h.2 he (fun _ => S.fixed _) hi (Real.exp_pos r) t
  rw [Real.log_exp] at hs
  exact DFunLike.congr_fun hs x

namespace Space

variable (S : Space G T R)

include S

theorem scale_future (h : StandardAt (G.net.alg forward) G.vacuum) (r t : ℝ) (x : E) :
    motion (standard h.1 h.2) r ((along T unit).U t x) =
      (along T unit).U (Real.exp r * t) (motion (standard h.1 h.2) r x) := by
  refine scale S h (fun t ht => ?_) r t x
  rw [translate_eq S.covariant]
  exact G.net.mono (forward_shift ht)

theorem scale_past (h : StandardAt (G.net.alg backward) G.vacuum) (r t : ℝ) (x : E) :
    motion (standard h.1 h.2) (-r) ((along T unit).U t x) =
      (along T unit).U (Real.exp r * t) (motion (standard h.1 h.2) (-r) x) := by
  have h' : StandardAt (G.net.alg backward).commutant G.vacuum :=
    ⟨h.2, by rw [VonNeumannAlgebra.commutant_commutant]; exact h.1⟩
  have hs := scale S h' (fun t ht => ?_) r t x
  · rwa [standard_commutant h.1 h.2 h'.2, motion_complement, motion_complement] at hs
  · rw [← conjugate_commutant]
    apply UniqueCFT.Entropy.PulseWord.Algebra.anti
    have he : translation T (t • unit) = (translation T ((-t) • unit))⁻¹ := by
      apply LinearIsometryEquiv.ext
      intro x
      change T.op (t • unit) x = T.op (-((-t) • unit)) x
      rw [neg_smul, neg_neg]
    rw [he, ← conjugate_le, translate_eq S.covariant]
    exact G.net.mono (backward_shift ht)

/-- The rescaling of time holds in the closed upper half-plane. -/
theorem scale_act {V : E →L[ℂ] E} (hn : ∀ x, ‖V x‖ = ‖x‖)
    (h : ∀ t x, V ((along T unit).U t x) = (along T unit).U (Real.exp r * t) (V x))
    {z : ℂ} (hz : 0 ≤ z.im) (x : E) :
    V (S.clock.act z x) = S.clock.act (Real.exp r * z) (V x) := by
  refine ((S.clock.upper x).map V fun x => (hn x).le).unique
    (((S.clock.upper (V x)).mono (hn x).le).scale (Real.exp_pos r)) (fun t => ?_) hz
  rw [S.clock_continues, h, ← ofReal_mul, S.clock_continues]

theorem act_derivative (hx : x ∈ (along T unit).generatorDomain) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun z => S.clock.act z x) (S.clock.act w (velocity (along T unit) x)) w := by
  have hd := ((S.clock.upper x).hol.differentiableAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds hw)).hasDerivAt
  have hs : HasDerivAt (fun t : ℝ => w + (t : ℂ)) 1 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := 0)).const_add w
  have h₁ := HasDerivAt.scomp (h := fun t : ℝ => w + (t : ℂ)) (0:ℝ)
    (by rw [ofReal_zero, add_zero]; exact hd) hs
  have h₂ := ((S.clock.act w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (velocity_deriv hx)
  have he : (fun z => S.clock.act z x) ∘ (fun t : ℝ => w + (t : ℂ)) =
      (S.clock.act w).restrictScalars ℝ ∘ fun t => (along T unit).U t x := by
    funext t
    exact S.clock_continues.add_real hw.le t x
  rw [he, one_smul] at h₁
  rwa [h₁.unique h₂] at hd

theorem act_scaled (hx : x ∈ (along T unit).generatorDomain) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun r : ℝ => S.clock.act (Real.exp r * w) x)
      (w • S.clock.act w (velocity (along T unit) x)) 0 := by
  have hs : HasDerivAt (fun r : ℝ => ((Real.exp r : ℝ) : ℂ) * w) w 0 := by
    have h := ((Real.hasDerivAt_exp 0).ofReal_comp).mul_const w
    rwa [Real.exp_zero, ofReal_one, one_mul] at h
  exact HasDerivAt.scomp (h := fun r : ℝ => ((Real.exp r : ℝ) : ℂ) * w) (0:ℝ)
    (by rw [Real.exp_zero, ofReal_one, one_mul]; exact S.act_derivative hx hw) hs

theorem real_scaled (hx : x ∈ (along T unit).generatorDomain) (t : ℝ) :
    HasDerivAt (fun r : ℝ => S.clock.act (Real.exp r * (t:ℂ)) x)
      ((t:ℂ) • S.clock.act t (velocity (along T unit) x)) 0 := by
  have hs : HasDerivAt (fun r : ℝ => Real.exp r * t) t 0 := by
    simpa using (Real.hasDerivAt_exp 0).mul_const t
  have hd := HasDerivAt.scomp (h := fun r : ℝ => Real.exp r * t) (0:ℝ)
    (by rw [Real.exp_zero, one_mul]; exact hasDerivAt_energy_at (along T unit) hx t) hs
  have he (u : ℝ) : S.clock.act u = (along T unit).U u := S.clock_continues u
  simp only [← ofReal_mul, he, velocity, map_smul, Complex.coe_smul]
  exact hd

/-- The product rule for a moving vector at a rescaled time. -/
theorem product_scaled {w : ℂ} (hw : 0 ≤ w.im) {F : ℝ → E} (hf : HasDerivAt F x₂ 0)
    (hd : HasDerivAt (fun r : ℝ => S.clock.act (Real.exp r * w) (F 0)) v 0) :
    HasDerivAt (fun r : ℝ => S.clock.act (Real.exp r * w) (F r)) (S.clock.act w x₂ + v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hd ⊢
  have hg : Tendsto (fun r : ℝ => ((Real.exp r : ℝ) : ℂ) * w) (𝓝[≠] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun r => ?_⟩
    · have hc : Continuous fun r : ℝ => ((Real.exp r : ℝ) : ℂ) * w := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · change 0 ≤ (((Real.exp r : ℝ) : ℂ) * w).im
      rw [im_ofReal_mul]
      exact mul_nonneg (Real.exp_pos r).le hw
  refine ((S.clock.tendsto_apply hw hg hf).add hd).congr fun r => ?_
  simp only [ContinuousLinearMap.map_smul_of_tower, map_sub, zero_add, ← smul_add, sub_add_sub_cancel]

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
