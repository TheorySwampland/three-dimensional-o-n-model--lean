module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Resolvent
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The Laplace transforms of the bridge times are positive. This keeps the resolvents of the step operator between zero and the potential itself, hence they exist at every positive rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {U : Space → ℝ≥0∞} {v a b f : Space → ℝ} {x : Space} {r : ℝ}

/-- The iterated potentials between two test functions are the normalized moments of a time. -/
def Bridged (U : Space → ℝ≥0∞) (v : Space → ℝ) : Prop :=
  ∀ a b : Space → ℝ, Test a → Test b →
    ∃ ρ, Moments ρ fun j => ∫ x, a x * chain U v b j x

theorem Test.product_integrable (ha : Test a) (f : Space →ᵇ ℝ) :
    Integrable fun x => a x * f x :=
  (ha.continuous.mul f.continuous).integrable_of_hasCompactSupport ha.compact.mul_right

/-- Integration against a test function. -/
def Test.read (ha : Test a) : (Space →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, a x * f x
      map_add' f g := by
        rw [← integral_add (ha.product_integrable f) (ha.product_integrable g)]
        exact integral_congr_ae (ae_of_all _ fun x => by
          change _ * (f x + g x) = _
          ring)
      map_smul' c f := by
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x => by
          change _ * (c * f x) = _
          ring) }
    (∫ x, a x) fun f => by
      change ‖∫ x, a x * f x‖ ≤ _
      have hi := ha.continuous.integrable_of_hasCompactSupport ha.compact (μ := volume)
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ fun x => ?_)
      rw [norm_mul,Real.norm_of_nonneg (ha.nonneg x)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (ha.nonneg x)

theorem Test.read_apply (ha : Test a) (f : Space →ᵇ ℝ) : ha.read f = ∫ x, a x * f x := rfl

/-- A bounded continuous function is nonnegative if its integral is nonnegative on all tests. -/
theorem nonneg_of_read (f : Space →ᵇ ℝ) (hf : ∀ a, ∀ ha : Test a, 0 ≤ ha.read f) (x : Space) :
    0 ≤ f x := by
  by_contra! hx
  obtain ⟨χ,_,hs,h₁,h₀⟩ : ∃ χ : C(Space,ℝ), χ x = 1 ∧ HasCompactSupport χ ∧ χ x ≠ 0 ∧
      ∀ y, 0 ≤ χ y := by
    let β : ContDiffBump x := ⟨1,2,one_pos,one_lt_two⟩
    refine ⟨⟨β,β.continuous⟩,?_,β.hasCompactSupport,?_,fun y => β.nonneg⟩
    · exact β.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    · change β x ≠ 0
      rw [β.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]
      exact one_ne_zero
  let a : Space → ℝ := fun y => χ y * max (-f y) 0
  have ha : Test a := ⟨χ.continuous.mul (f.continuous.neg.max continuous_const),
    hs.mul_right,fun y => mul_nonneg (h₀ y) (le_max_right _ _)⟩
  have hp : 0 < ∫ y, a y * max (-f y) 0 := by
    refine (ha.continuous.mul (f.continuous.neg.max continuous_const)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      ha.compact.mul_right (fun y => mul_nonneg (ha.nonneg y) (le_max_right _ _)) (x := x) ?_
    have hm : max (-f x) 0 = -f x := max_eq_left (neg_nonneg.mpr hx.le)
    have hn : -f x ≠ 0 := neg_ne_zero.mpr hx.ne
    simp only [a,hm]
    exact mul_ne_zero (mul_ne_zero h₁ hn) hn
  have he := hf a ha
  rw [ha.read_apply] at he
  have hq : (∫ y, a y * f y) = -∫ y, a y * max (-f y) 0 := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change χ y * max (-f y) 0 * f y = -(χ y * max (-f y) 0 * max (-f y) 0)
    rcases le_total (-f y) 0 with hy|hy
    · rw [max_eq_right hy]; ring
    · rw [max_eq_left hy]; ring
  rw [hq] at he
  exact absurd he (by linarith)

/-- Between zero and the free potential. -/
theorem Test.sandwich (hv : Test v) (h : Green U) (hB : Bridged U v) (hr : 0 ≤ r)
    (hu : ∀ s ∈ Icc 0 r, IsUnit (1+s•hv.step h)) (hb : Test b) (x : Space) :
    0 ≤ Ring.inverse (1+r•hv.step h) (hb.pot h) x ∧
      Ring.inverse (1+r•hv.step h) (hb.pot h) x ≤ hb.pot h x := by
  let T := hv.step h
  have hk (a) (ha : Test a) : 0 ≤ ha.read (Ring.inverse (1+r•T) (hb.pot h)) ∧
      ha.read (Ring.inverse (1+r•T) (hb.pot h)) ≤ ha.read (hb.pot h) := by
    obtain ⟨ρ,hρ⟩ := hB a b ha hb
    have hm : Moments ρ fun j => ha.read ((T^j) (hb.pot h)) := by
      simpa only [ha.read_apply,T,hv.step_power h hb] using hρ
    have := hm.finite
    rw [← hm.resolvent hr hu]
    refine ⟨integral_nonneg fun t => (Real.exp_pos _).le,?_⟩
    have h0 := hm.value 0
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul] at h0
    change _ = ha.read (hb.pot h) at h0
    rw [← h0]
    have hexp : ∀ᵐ t ∂ρ, Real.exp (-(r*t)) ≤ 1 := by
      filter_upwards [hm.nonneg] with t ht
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr ht))
    refine integral_mono_ae ((integrable_const (1:ℝ)).mono' (by fun_prop) ?_)
      (integrable_const _) hexp
    filter_upwards [hexp] with t ht
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨nonneg_of_read _ (fun a ha => (hk a ha).1) x,?_⟩
  have hs := nonneg_of_read (hb.pot h - Ring.inverse (1+r•T) (hb.pot h))
    (fun a ha => by rw [map_sub]; exact sub_nonneg.mpr (hk a ha).2) x
  exact sub_nonneg.mp hs

theorem Test.step_pot (hv : Test v) (h : Green U) (f : Space →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ hb : Test (fun y => v y * f y), hv.step h f = hb.pot h :=
  ⟨⟨(hv.weighted f).1,(hv.weighted f).2,fun x => mul_nonneg (hv.nonneg x) (hf x)⟩,rfl⟩

/-- The resolvent exists at every rate. -/
theorem Test.unit (hv : Test v) (h : Green U) (hB : Bridged U v) (hr : 0 ≤ r) :
    IsUnit (1+r•hv.step h) := by
  let T := hv.step h
  obtain ⟨C,hC,hc⟩ := hv.pot_bounded h
  refine exists_resolvent (T := T) (c := C) (fun r hr hu => ?_) hr
  let R := Ring.inverse (1+r•T)
  have hp (f : Space →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (x : Space) :
      0 ≤ R (T f) x ∧ R (T f) x ≤ T f x := by
    obtain ⟨hb,he⟩ := hv.step_pot h f hf
    change 0 ≤ R (hv.step h f) x ∧ R (hv.step h f) x ≤ hv.step h f x
    rw [he]
    exact hv.sandwich h hB hr hu hb x
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg f))).mpr fun x => ?_
  let s := BoundedContinuousFunction.const Space ‖f‖
  have hs : R (T s) x ≤ C*‖f‖ := by
    refine (hp s (fun _ => norm_nonneg f) x).2.trans ?_
    refine (le_abs_self _).trans ((hv.step_bound h s x).trans ?_)
    rw [BoundedContinuousFunction.norm_const_eq,norm_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg f)
  have h₁ := (hp (s-f) (fun y => sub_nonneg.mpr (le_of_abs_le (f.norm_coe_le_norm y))) x).1
  have h₂ := (hp (s+f) (fun y => neg_le_iff_add_nonneg'.mp (neg_le_of_abs_le (f.norm_coe_le_norm y))) x).1
  rw [map_sub,map_sub] at h₁
  rw [map_add,map_add] at h₂
  change 0 ≤ R (T s) x - R (T f) x at h₁
  change 0 ≤ R (T s) x + R (T f) x at h₂
  change |R (T f) x| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
