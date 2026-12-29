module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PacketCone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A radial kernel with a holomorphic profile has a joint spectrum in the
light cone, as soon as its positive-time sections are positive. The two
oblique continuations are read from the same profile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open MeasureTheory Set QFTInfra.Foundation NonzeroQFT
open Critical.Rotation (EnergyPoint Plane rightPlane Slice Cross spatialTrace support_cone)
open NonGaussian.Harmonic
open NonGaussian.Harmonic.Pair (axisPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial place place_sq undelay)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (SpaceTimeHankelPositive packetEnergyFourier)

variable {P : Point 2 → ℝ} {F : ℂ → ℂ} {d : ℝ}

noncomputable def root (z : ℂ) (y : ℝ) : ℂ := (z^2 + (y:ℂ)^2)^(1/2:ℂ)

private theorem root_sq (z : ℂ) (y : ℝ) : root z y^2 = z^2 + (y:ℂ)^2 := by
  rw [root,← Complex.cpow_nat_mul]
  norm_num

private theorem slit {z : ℂ} (hz : 0 < z.re) (y : ℝ) : z^2 + (y:ℂ)^2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h₁,h₂⟩ := h
  have hi : (z^2 + (y:ℂ)^2).im = 2*(z.re*z.im) := by simp [sq,Complex.mul_im]; ring
  have hr : (z^2 + (y:ℂ)^2).re = z.re^2 - z.im^2 + y^2 := by simp [sq,Complex.mul_re]
  rw [hi] at h₂
  have hz' : z.im = 0 := by
    rcases mul_eq_zero.mp (by linarith only [h₂] : z.re*z.im = 0) with h | h
    · exact absurd h hz.ne'
    · exact h
  rw [hr,hz'] at h₁
  nlinarith only [h₁,sq_nonneg y,mul_pos hz hz]

private theorem root_nonneg {z : ℂ} (hz : 0 < z.re) (y : ℝ) : 0 < (root z y).re := by
  let w := z^2 + (y:ℂ)^2
  have hs : w ∈ Complex.slitPlane := slit hz y
  have hw : w ≠ 0 := Complex.slitPlane_ne_zero hs
  have hi : (Complex.log w * (1/2:ℂ)).im = w.arg/2 := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,Complex.im_mul_ofReal,Complex.log_im]
    ring
  change 0 < (w^(1/2:ℂ)).re
  rw [Complex.cpow_def_of_ne_zero hw,Complex.exp_re,hi]
  have h₁ := Complex.neg_pi_lt_arg w
  have h₂ := (Complex.arg_le_pi w).lt_of_ne (Complex.mem_slitPlane_iff_arg.mp hs).1
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith only [h₁],by linarith only [h₂]⟩)

/-- The square root stays at least as far to the right as its argument. -/
theorem root_re {z : ℂ} (hz : 0 < z.re) (y : ℝ) : z.re ≤ (root z y).re := by
  let w := root z y
  have hw : w^2 = z^2 + (y:ℂ)^2 := root_sq z y
  have hp : 0 < w.re := root_nonneg hz y
  have hr := congrArg Complex.re hw
  have hi := congrArg Complex.im hw
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at hr hi
  by_contra! h
  change w.re < z.re at h
  have hi' : w.re*w.im = z.re*z.im := by linarith only [hi]
  have hb : z.im^2 ≤ w.im^2 := by
    have h₁ : (w.re*w.im)^2 = (z.re*z.im)^2 := by rw [hi']
    have h₂ : w.re^2 ≤ z.re^2 := pow_le_pow_left₀ hp.le h.le 2
    have h₃ : w.re^2 * z.im^2 ≤ w.re^2 * w.im^2 := by
      calc
        _ ≤ z.re^2 * z.im^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
        _ = _ := by linarith only [h₁,mul_pow w.re w.im 2,mul_pow z.re z.im 2]
    exact le_of_mul_le_mul_left h₃ (by positivity)
  nlinarith only [hr,hb,sq_nonneg y,mul_pos (sub_pos.mpr h) (add_pos hp hz)]

private theorem root_diff {z : ℂ} (hz : 0 < z.re) (y : ℝ) :
    DifferentiableAt ℂ (fun z => root z y) z :=
  DifferentiableAt.cpow_const (by fun_prop) (slit hz y)

private theorem root_continuous : ContinuousOn (fun q : ℂ × ℝ => root q.1 q.2) (rightPlane ×ˢ univ) := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.cpow (by fun_prop) continuousAt_const (slit hq.1 q.2)

private theorem root_real {x : ℝ} (hx : 0 < x) (y : ℝ) : root (x:ℂ) y = (√(x^2+y^2) : ℝ) := by
  rw [root,show ((x:ℂ)^2 + (y:ℂ)^2) = ((x^2+y^2 : ℝ) : ℂ) by push_cast; rfl,
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,← Complex.ofReal_cpow (by positivity),
    Real.sqrt_eq_rpow]

private noncomputable def oblique (d : ℝ) (z : ℂ) : ℂ := (z+d)/(√2:ℝ)

private theorem oblique_re (d : ℝ) (z : ℂ) : (oblique d z).re = (z.re+d)/√2 := by
  rw [oblique,Complex.div_ofReal_re,Complex.add_re,Complex.ofReal_re]

private theorem slice (hF : DifferentiableOn ℂ F rightPlane)
    (hb : ∀ δ > (0:ℝ), ∃ B : ℝ, ∀ z : ℂ, δ ≤ z.re → ‖F z‖ ≤ B) (hd : 0 < d) :
    Nonempty (Slice rightPlane fun u v : ℝ => F (√(((u+d)/√2)^2 + ((v+d)/√2)^2) : ℝ)) := by
  have h₂ : 0 < √(2:ℝ) := by positivity
  obtain ⟨B,hB⟩ := hb (d/√2) (by positivity)
  have hz {z : ℂ} (hz : z ∈ rightPlane) : 0 < (oblique d z).re := by
    have : 0 < z.re := hz
    rw [oblique_re]
    positivity
  have hd' {z : ℂ} (h : z ∈ rightPlane) : d/√2 ≤ (oblique d z).re := by
    rw [oblique_re]
    gcongr
    exact le_add_of_nonneg_left (le_of_lt h)
  refine ⟨⟨fun z v => F (root (oblique d z) ((v+d)/√2)),B,(norm_nonneg _).trans (hB (d/√2 : ℝ) (by simp)),
    ?_,fun v z h => ?_,fun z h v => hB _ ((hd' h).trans (root_re (hz h) _)),fun u hu v => ?_⟩⟩
  · refine hF.continuousOn.comp (t := rightPlane) (f := fun q : ℂ × ℝ =>
      root (oblique d q.1) ((q.2+d)/√2)) ?_ fun q hq => (hz hq.1).trans_le (root_re (hz hq.1) _)
    exact root_continuous.comp (f := fun q : ℂ × ℝ => (oblique d q.1,(q.2+d)/√2))
      (by unfold oblique; fun_prop) fun q hq => ⟨hz hq.1,mem_univ _⟩
  · have hr : 0 < (root (oblique d z) ((v+d)/√2)).re := (hz h).trans_le (root_re (hz h) _)
    have ho : IsOpen rightPlane := isOpen_lt continuous_const Complex.continuous_re
    refine (((hF.differentiableAt (ho.mem_nhds hr)).comp z
      ((root_diff (hz h) _).comp z (by unfold oblique; fun_prop)))).differentiableWithinAt
  · have hu' : 0 < u := by simpa [rightPlane] using hu
    have hx : 0 < (u+d)/√2 := by positivity
    rw [← root_real hx,oblique]
    push_cast
    rfl

/-- The holomorphic profile and the positivity of the sections suffice. -/
theorem law_of_radial (ho : Radial P) (hF : DifferentiableOn ℂ F rightPlane)
    (hb : ∀ δ > (0:ℝ), ∃ B : ℝ, ∀ z : ℂ, δ ≤ z.re → ‖F z‖ ≤ B)
    (he : ∀ r > (0:ℝ), F r = P (axisPoint r))
    (hp : ∀ d > (0:ℝ), SpaceTimeHankelPositive (fun t (y : Plane) => (P (place (d+t) y) : ℂ))) :
    ∃ σ, Law P σ := by
  have hread (t : ℝ) (ht : 0 < t) (y : Plane) :
      (P (place t y) : ℂ) = F (√(t^2+‖y‖^2) : ℝ) := by
    have hl : Magnetic.length (place t y) = √(t^2+‖y‖^2) := by
      rw [← place_sq]
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [ho,hl,he _ (Real.sqrt_pos.mpr (by positivity))]
  refine undelay fun d hd => ?_
  obtain ⟨B,hB⟩ := hb d hd
  have hlow (t : ℝ) (ht : 0 ≤ t) (y : Plane) : d ≤ √((d+t)^2+‖y‖^2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [sq_nonneg ‖y‖,mul_nonneg hd.le ht,sq_nonneg t]
  obtain ⟨ρ,hρ,hρ'⟩ := OrderedPhase.Rotation.exists_joint_spectrum_on (hp d hd) (by
      have hc : ContinuousOn (fun q : ℝ × Plane => F (√((d+q.1)^2+‖q.2‖^2) : ℝ)) {q | 0 ≤ q.1} := by
        refine hF.continuousOn.comp (t := rightPlane)
          (f := fun q : ℝ × Plane => ((√((d+q.1)^2+‖q.2‖^2) : ℝ) : ℂ)) (by fun_prop) fun q hq => ?_
        change 0 < ((√((d+q.1)^2+‖q.2‖^2) : ℝ) : ℂ).re
        rw [Complex.ofReal_re]
        exact hd.trans_le (hlow q.1 hq q.2)
      exact hc.congr fun q hq => hread (d+q.1) (add_pos_of_pos_of_nonneg hd hq) q.2)
    ⟨B,fun t ht y => by
      rw [hread (d+t) (add_pos_of_pos_of_nonneg hd ht) y]
      exact hB _ (by rw [Complex.ofReal_re]; exact hlow t ht y)⟩
  refine ⟨ρ,?_,hρ'⟩
  refine Filter.mem_of_superset ρ.toMeasure.support_mem_ae (support_cone hρ fun i => ?_)
  obtain ⟨s⟩ := slice hF hb hd
  refine ⟨0,_,le_rfl,⟨⟨s⟩,⟨?_⟩⟩,fun u v hu hv => ?_⟩
  · refine cast (congrArg (Slice rightPlane) ?_) s
    funext u v
    rw [Function.swap,add_comm]
  · rw [spatialTrace,zero_add,hρ' _ (by positivity),hread _ (by positivity)]
    congr 3
    have h2 : √(2:ℝ)^2 = 2 := Real.sq_sqrt two_pos.le
    rw [show ‖(EuclideanSpace.single i ((u-v)/2) : Plane)‖^2 = ((u-v)/2)^2 by
      simp only [PiLp.norm_single,Real.norm_eq_abs,sq_abs],div_pow (u+d),
      div_pow (v+d),h2]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
