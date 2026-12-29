module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Cone
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cone generator maps smooth local graph pairs to smooth local graph
pairs of any larger double cone. It is a difference of two generators which
preserve the closed graphs of their double cones. Smoothness in time follows
from the commutator with the energy, one derivative at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open Complex Filter Set
open scoped Topology ComplexConjugate ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ σ s r t : ℝ} {x y : E}

/-- A class of vectors closed under the generator consists of smooth vectors. -/
theorem smooth_of_closed {U : OneParameterUnitaryGroup E} (P : E → Prop)
    (h : ∀ a, P a → ∃ b, P b ∧ HasDerivAt (fun t => U.U t a) b 0) {a : E} (ha : P a) :
    SmoothVector U a := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing a with
  | zero => exact contDiff_zero.mpr (U.continuous a)
  | succ n ih =>
    obtain ⟨b, hb, hd⟩ := h a ha
    have hm : a ∈ U.generatorDomain := mem_generatorDomain_of_hasDerivAt U hd
    have he (t : ℝ) : HasDerivAt (fun t => U.U t a) (U.U t b) t := by
      have hv := hasDerivAt_energy_at U hm t
      rwa [← map_smul, show I • energy U a = b from velocity_eq hd] at hv
    rw [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (he t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t => U.U t a) = fun t => U.U t b from funext fun t => (he t).deriv]
    exact ih hb

namespace Speed

variable (h : Speed G T)

include h

private theorem pair_ball (hr : 0 < r) (hg : (x,y) ∈ Pair.graph (G.net.alg (Dilation.ball s r)) G.vacuum)
    (hx : x ∈ (flow (h.ball s r hr)).generatorDomain)
    (hy : y ∈ (flow (h.ball s r hr)).generatorDomain) :
    (velocity (flow (h.ball s r hr)) x, velocity (flow (h.ball s r hr)) y) ∈
      Pair.graph (G.net.alg (core (r+|s|))) G.vacuum := by
  refine Pair.mono (G.net.mono (ball_core s r)) (Pair.derivative (velocity_deriv hx)
    (velocity_deriv hy) (.of_forall fun t => ?_))
  have hb := h.ball s r hr
  exact (Pair.graph_iff hb.1 hb.2).mpr (((Pair.graph_iff hb.1 hb.2).mp hg).motion t)

omit h in
/-- The localization region lies in both shifted double cones. -/
theorem core_ball (hs : ρ + |s| ≤ r) : core ρ ⊆ Dilation.ball s r := by
  intro p hp
  refine ⟨p + (-s) • unit, ?_, ?_⟩
  · change ‖UniqueCFT.Geometry.Pulse.position (p + (-s) • unit)‖ +
      |UniqueCFT.Geometry.Pulse.time (p + (-s) • unit)| < r
    rw [position_shift, time_shift]
    have ha := abs_add_le (UniqueCFT.Geometry.Pulse.time p) (-s)
    rw [abs_neg] at ha
    linarith [show ‖UniqueCFT.Geometry.Pulse.position p‖ +
      |UniqueCFT.Geometry.Pulse.time p| < ρ from hp]
  · change p + (-s) • unit + s • unit = p
    rw [neg_smul, neg_add_cancel_right]

/-- The generator of the future cone is bounded by a graph norm. -/
theorem control (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, Local G T ρ x y →
    x ∈ (flow h.future).generatorDomain ∧ ‖velocity (flow h.future) x‖ ≤
      C * (‖x‖ + ‖y‖ + ‖(velocity (along T unit))^[5] x‖) := by
  have h₁ := h.ball 1 (ρ+2) (by linarith)
  have h₂ := h.ball (-1) (ρ+2) (by linarith)
  obtain ⟨C₁,hC₁⟩ := h.bound ρ 1 (ρ+2) hρ (by rw [abs_one]; linarith) h₁
  obtain ⟨C₂,hC₂⟩ := h.bound ρ (-1) (ρ+2) hρ (by rw [abs_neg, abs_one]; linarith) h₂
  refine ⟨(ρ+2)/(2*1) * (|C₁|+|C₂|), by positivity, fun x y hl => ?_⟩
  obtain ⟨hm, he⟩ := h.forward ρ 1 (ρ+2) hρ one_pos (by linarith) x y hl h₁ h₂
  refine ⟨hm, ?_⟩
  let N := ‖x‖ + ‖y‖ + ‖(velocity (along T unit))^[5] x‖
  have hN : 0 ≤ N := by positivity
  rw [velocity, norm_smul, norm_I, one_mul, he, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  rw [add_mul]
  exact add_le_add ((hC₁ x y hl).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN))
    ((hC₂ x y hl).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN))

theorem mem (hρ : 0 < ρ) (hl : Local G T ρ x y) : x ∈ (flow h.future).generatorDomain := by
  obtain ⟨_,_,hC⟩ := h.control hρ
  exact (hC x y hl).1

/-- The graph part of the statement. -/
theorem repeat_graph (hρ : 0 < ρ) (hσ : ρ < σ) (hl : Local G T ρ x y) :
    (velocity (flow h.future) x, velocity (flow h.future) y) ∈
      Pair.graph (G.net.alg (core σ)) G.vacuum := by
  let s := (σ-ρ)/4
  let r := ρ+2*s
  have hs : 0 < s := by unfold s; linarith
  have hr : 0 < r := by unfold r; linarith
  have hsr : ρ + s < r := by unfold r; linarith
  have h₁ := h.ball s r hr
  have h₂ := h.ball (-s) r hr
  have hc₁ : ρ + |s| < r := by rwa [abs_of_pos hs]
  have hc₂ : ρ + |(-s)| < r := by rwa [abs_neg, abs_of_pos hs]
  have hu : r + |s| ≤ σ := by rw [abs_of_pos hs]; unfold r s; linarith
  have hu' : r + |(-s)| ≤ σ := by rwa [abs_neg]
  obtain ⟨_,hb₁⟩ := h.bound ρ s r hρ hc₁ h₁
  obtain ⟨_,hb₂⟩ := h.bound ρ (-s) r hρ hc₂ h₂
  have hp₁ := Pair.mono (G.net.mono (core_mono hu)) (h.pair_ball hr
    (Pair.mono (G.net.mono (core_ball hc₁.le)) hl.graph) (hb₁ x y hl).1 (hb₁ y x hl.swap).1)
  have hp₂ := Pair.mono (G.net.mono (core_mono hu')) (h.pair_ball hr
    (Pair.mono (G.net.mono (core_ball hc₂.le)) hl.graph) (hb₂ x y hl).1 (hb₂ y x hl.swap).1)
  have he (z w : E) (hz : Local G T ρ z w) : velocity (flow h.future) z =
      (r/(2*s)) • (velocity (flow h₁) z + (-1:ℝ) • velocity (flow h₂) z) := by
    rw [velocity, (h.forward ρ s r hρ hs hsr z w hz h₁ h₂).2, velocity, velocity]
    module
  rw [he x y hl, he y x hl.swap]
  exact Pair.real _ (Pair.add hp₁ (Pair.real _ hp₂))

variable (S : Space G T R)

include S

/-- The commutator of the two generators on a smooth local vector. -/
theorem commutator (hρ : 0 < ρ) (hl : Local G T ρ x y) :
    HasDerivAt (fun t => (along T unit).U t (velocity (flow h.future) x))
      (velocity (flow h.future) (velocity (along T unit) x) - velocity (along T unit) x) 0 := by
  let U := along T unit
  let V := flow h.future
  let b := velocity U x
  have hb : Local G T (ρ+1) b (velocity U y) := hl.velocity S (by linarith)
  have hv (t : ℝ) : velocity V (U.U t x) = U.U t (velocity V x) + t • U.U t b := by
    have hx := h.mem hρ hl
    have h₀ : (flow h.future).U 0 x = x := by
      rw [(flow h.future).zero]
      rfl
    have hd := S.product_scaled (w := t) (by simp) (velocity_deriv hx)
      (by rw [h₀]; exact S.real_scaled hl.left.mem t)
    have hf : (fun r : ℝ => S.clock.act (Real.exp r * (t:ℂ)) (V.U r x)) =
        fun r => V.U r (U.U t x) := by
      funext r
      rw [← ofReal_mul]
      exact (DFunLike.congr_fun (S.clock_continues _) _).trans
        (S.scale_future h.future r t x).symm
    rw [hf] at hd
    refine (velocity_eq hd).trans ?_
    rw [Complex.coe_smul]
    exact congrArg₂ (fun A B : E →L[ℂ] E => A (velocity V x) + t • B b)
      (S.clock_continues t) (S.clock_continues t)
  obtain ⟨C, hC, hc⟩ := h.control (show 0 < ρ+1 by linarith)
  have hs : HasDerivAt (fun t => velocity V (U.U t x)) (velocity V b) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
    let q (z : E) (t : ℝ) : E := t⁻¹ • (U.U t z - z) - velocity U z
    have hq {z : E} (hz : SmoothVector U z) : Tendsto (fun t => ‖q z t‖) (𝓝[≠] 0) (𝓝 0) := by
      have hd := (velocity_deriv hz.mem).tendsto_slope_zero
      simp only [zero_add, U.zero, one_apply_eq_self] at hd
      exact tendsto_iff_norm_sub_tendsto_zero.mp hd
    have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t| < 1 := by
      have ha : Continuous fun t : ℝ => |t| := continuous_abs
      exact (ha.continuousAt.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
    have hlim := ((((hq hl.left).add (hq hl.right)).add
      (hq (SmoothVector.iterate 5 hl.left))).const_mul C)
    rw [add_zero, add_zero, mul_zero] at hlim
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [ht] with t h't
    have hq' : Local G T (ρ+1) (q x t) (q y t) := by
      have h₁ := ((hl.shift S t).mono (by linarith : ρ+|t| ≤ ρ+1)).add
        ((hl.mono (by linarith : ρ ≤ ρ+1)).smul (-1))
      have h₂ := (h₁.smul (t⁻¹:ℝ)).add (hb.smul (-1))
      simpa only [q, map_neg, map_one, Complex.conj_ofReal, Complex.coe_smul, neg_smul, one_smul,
        ← sub_eq_add_neg] using h₂
    have h5 : (velocity U)^[5] (q x t) = q ((velocity U)^[5] x) t := by
      have e (z : E) : q z t = ((t⁻¹:ℝ):ℂ) • (U.U t z + (-1:ℂ) • z) + (-1:ℂ) • velocity U z := by
        simp only [q, Complex.coe_smul]
        module
      have s₁ := SmoothVector.shift t hl.left
      have s₂ := SmoothVector.smul (-1) hl.left
      have s₃ := SmoothVector.add s₁ s₂
      rw [e, e, iterate_add _ (SmoothVector.smul _ s₃) (SmoothVector.smul _ hl.left.velocity_mem),
        iterate_smul _ _ s₃, iterate_add _ s₁ s₂, iterate_shift _ _ hl.left,
        iterate_smul _ _ hl.left, iterate_smul _ _ hl.left.velocity_mem,
        ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
        Function.iterate_succ_apply' (velocity (along T unit)) 5]
    have he : t⁻¹ • (velocity V (U.U (0+t) x) - velocity V (U.U 0 x)) - velocity V b =
        velocity V (q x t) := by
      have m₀ := h.mem hρ hl
      have m₁ := h.mem (show 0 < ρ+|t| by positivity) (hl.shift S t)
      have m₂ := h.mem (by linarith) hb
      refine (velocity_eq ?_).symm
      have hd := (((velocity_deriv m₁).sub (velocity_deriv m₀)).const_smul t⁻¹).sub
        (velocity_deriv m₂)
      rw [zero_add, U.zero, one_apply_eq_self]
      refine hd.congr_of_eventuallyEq (.of_forall fun u => ?_)
      simp only [q, map_sub, ContinuousLinearMap.map_smul_of_tower, Pi.sub_apply, Pi.smul_apply]
      rfl
    rw [he]
    refine (hc _ _ hq').2.trans_eq ?_
    rw [h5]
  have hl' : HasDerivAt (fun t : ℝ => t • U.U t b) b 0 := by
    have hd := (hasDerivAt_id (0:ℝ)).smul (velocity_deriv hb.left.mem)
    refine (show HasDerivAt (fun t : ℝ => t • U.U t b) _ 0 from hd).congr_deriv ?_
    rw [id, zero_smul, zero_add, one_smul, OneParameterUnitaryGroup.zero]
    rfl
  refine (hs.sub hl').congr_of_eventuallyEq (.of_forall fun t => ?_)
  change U.U t (velocity V x) = velocity V (U.U t x) - t • U.U t b
  rw [hv, add_sub_cancel_right]

theorem smooth (hρ : 0 < ρ) (hl : Local G T ρ x y) :
    SmoothVector (along T unit) (velocity (flow h.future) x) := by
  refine smooth_of_closed (fun a => ∃ ρ x y c, 0 < ρ ∧ Local G T ρ x y ∧
    SmoothVector (along T unit) c ∧ a = velocity (flow h.future) x + c) ?_
    ⟨ρ, x, y, 0, hρ, hl, ?_, (add_zero _).symm⟩
  · rintro _ ⟨ρ, x, y, c, hρ, hl, hc, rfl⟩
    refine ⟨_, ⟨ρ+1, _, _, (-1:ℂ) • velocity (along T unit) x + velocity (along T unit) c,
      by linarith, hl.velocity S (by linarith), SmoothVector.add
        (SmoothVector.smul _ hl.left.velocity_mem) hc.velocity_mem, rfl⟩, ?_⟩
    simp only [map_add]
    refine ((h.commutator S hρ hl).add (velocity_deriv hc.mem)).congr_deriv ?_
    module
  · unfold SmoothVector
    simp only [map_zero]
    exact contDiff_const

/-- The generator maps smooth local pairs to smooth local pairs. -/
theorem repeated (hρ : 0 < ρ) (hσ : ρ < σ) (hl : Local G T ρ x y) :
    Local G T σ (velocity (flow h.future) x) (velocity (flow h.future) y) :=
  ⟨h.repeat_graph hρ hσ hl, h.smooth S hρ hl, h.smooth S hρ hl.swap⟩

end Speed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
