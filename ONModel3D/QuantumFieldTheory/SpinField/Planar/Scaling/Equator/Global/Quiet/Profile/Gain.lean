module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Visit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The strength of the source as a function of the chord. It has a
quadratic expansion at chord one with a cubic error that is uniform in
the length, and it decreases on every range of steady lengths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory Filter Set Real
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t w : ℝ} {f : ℝ → ℝ}

private noncomputable def higher (k : ℕ) : ℝ → ℝ := deriv^[k] bump

private theorem higher_smooth (k : ℕ) : ContDiff ℝ ∞ (higher k) := by
  induction k with
  | zero => exact bump_smooth
  | succ k ih =>
    unfold higher
    rw [Function.iterate_succ_apply']
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem higher_compact (k : ℕ) : HasCompactSupport (higher k) := by
  induction k with
  | zero => exact bump_compact
  | succ k ih =>
    unfold higher
    rw [Function.iterate_succ_apply']
    exact ih.deriv

private theorem higher_support (k : ℕ) {v : ℝ} (hv : 1 < |v|) : higher k v = 0 := by
  induction k generalizing v with
  | zero => exact bump_support hv
  | succ k ih =>
    have h : higher k =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv] with w hw using ih hw
    unfold higher at h ⊢
    rw [Function.iterate_succ_apply',h.deriv_eq,deriv_const]

private theorem higher_zero (k : ℕ) : ∫ v, higher (k+1) v = 0 := by
  have hd (v : ℝ) : HasDerivAt (higher k) (higher (k+1) v) v := by
    have h := ((higher_smooth k).differentiable (by simp) v).hasDerivAt
    unfold higher at h ⊢
    rwa [Function.iterate_succ_apply']
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((higher_smooth _).continuous.integrable_of_hasCompactSupport (higher_compact _))
    ((higher_smooth _).continuous.integrable_of_hasCompactSupport (higher_compact _))

private theorem higher_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ Icc 1 3, ∀ t, |smooth ν (higher k) t| ≤ C := by
  obtain ⟨C,hC,h⟩ := smooth_zero hν
  let A (k : ℕ) := C * ∫ v, |higher k v|
  have hA (k : ℕ) : 0 ≤ A k := mul_nonneg hC.le (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨A 1 + A 2 + A 3 + 1,by linarith only [hA 1,hA 2,hA 3],fun k hk t => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk.1
  have hn : n ≤ 2 := by have := hk.2; omega
  refine (h (higher_smooth _).continuous (higher_compact _) (fun _ => higher_support _)
    (higher_zero n) t).trans ?_
  change A (n+1) ≤ _
  interval_cases n <;> linarith only [hA 1,hA 2,hA 3]

private theorem higher_step (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (t : ℝ) (hw : 0 < w) :
    HasDerivAt (fun w => smooth ν (higher k) (t+log w)) (smooth ν (higher (k+1)) (t+log w) / w) w := by
  have h := (smooth_deriv hν (higher_smooth k) (higher_compact k) (t+log w)).comp w
    ((hasDerivAt_log hw.ne').const_add t)
  have he : deriv (higher k) = higher (k+1) := by unfold higher; rw [Function.iterate_succ_apply']
  rw [he,← div_eq_mul_inv] at h
  exact h

private theorem gain_exp (hw : 0 < w) :
    gain ν t w = exp (-(3*log w) + (smooth ν bump t - smooth ν bump (t+log w))/2) := by
  rw [gain,amp,amp,← exp_sub,exp_add,exp_neg,mul_comm 3,exp_mul,exp_log hw]
  congr 2
  · norm_cast
  · ring

private theorem cubic {f₀ f₁ f₂ f₃ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h₀ : ∀ w ∈ Icc (1:ℝ) 2, HasDerivAt f₀ (f₁ w) w) (h₁ : ∀ w ∈ Icc (1:ℝ) 2, HasDerivAt f₁ (f₂ w) w)
    (h₂ : ∀ w ∈ Icc (1:ℝ) 2, HasDerivAt f₂ (f₃ w) w) (h₃ : ∀ w ∈ Icc (1:ℝ) 2, |f₃ w| ≤ M)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : |f₀ (1+y) - (f₀ 1 + f₁ 1*y + f₂ 1/2*y^2)| ≤ M*y^3 := by
  have hm {z u : ℝ} (hz : z ∈ Icc 0 u) (hu : u ≤ 1) : 1+z ∈ Icc (1:ℝ) 2 :=
    ⟨by linarith only [hz.1],by linarith only [hz.2,hu]⟩
  have step {g g' : ℝ → ℝ} {B u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
      (hg : ∀ z ∈ Icc 0 u, HasDerivAt g (g' z) z) (hb : ∀ z ∈ Icc 0 u, |g' z| ≤ B) (hz : g 0 = 0) :
      |g u| ≤ B*u := by
    have h := (convex_Icc (0:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hg z hz).hasDerivWithinAt) hb ⟨le_rfl,hu.1⟩ ⟨hu.1,le_rfl⟩
    rwa [hz,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu.1] at h
  have shift {g g' : ℝ → ℝ} {u z : ℝ} (hg : ∀ w ∈ Icc (1:ℝ) 2, HasDerivAt g (g' w) w)
      (hz : z ∈ Icc 0 u) (hu : u ≤ 1) : HasDerivAt (fun z => g (1+z)) (g' (1+z)) z := by
    simpa using (hg _ (hm hz hu)).comp_const_add 1 z
  have r₂ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |f₂ (1+u) - f₂ 1| ≤ M*u :=
    step (g := fun z => f₂ (1+z) - f₂ 1) hu (fun z hz => (shift h₂ hz hu.2).sub_const _)
      (fun z hz => h₃ _ (hm hz hu.2)) (by simp)
  have r₁ (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |f₁ (1+u) - f₁ 1 - f₂ 1*u| ≤ M*u*u := by
    refine step (g := fun z => f₁ (1+z) - f₁ 1 - f₂ 1*z) (g' := fun z => f₂ (1+z) - f₂ 1) hu
      (fun z hz => ?_) (fun z hz => (r₂ z ⟨hz.1,hz.2.trans hu.2⟩).trans
        (mul_le_mul_of_nonneg_left hz.2 hM)) (by simp)
    exact (((shift h₁ hz hu.2).sub_const (f₁ 1)).sub ((hasDerivAt_id z).const_mul (f₂ 1))).congr_deriv
      (by rw [mul_one])
  have h := step (B := M*y*y) (g := fun z => f₀ (1+z) - (f₀ 1 + f₁ 1*z + f₂ 1/2*z^2))
    (g' := fun z => f₁ (1+z) - f₁ 1 - f₂ 1*z) hy (fun z hz => ?_) (fun z hz =>
      (r₁ z ⟨hz.1,hz.2.trans hy.2⟩).trans (mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hM) hz.2 hz.1
        (mul_nonneg hM hy.1))) (by simp)
  · exact h.trans_eq (by ring)
  · have hp := (((hasDerivAt_id z).const_mul (f₁ 1)).const_add (f₀ 1)).add
      (((hasDerivAt_id z).pow 2).const_mul (f₂ 1/2))
    refine ((shift h₀ hz hy.2).sub hp).congr_deriv ?_
    simp only [id]
    ring

/-- The coefficients depend on the length, their bound does not. -/
theorem gain_taylor (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ∃ a b : ℝ, |a| ≤ C ∧ |b| ≤ C ∧ ∀ y ∈ Icc (0:ℝ) 1,
      |gain ν t (1+y) - (1 + a*y + b*y^2)| ≤ C*y^3 := by
  obtain ⟨A,hA,hb⟩ := higher_bound hν
  obtain ⟨D,hD,hg⟩ := gain_bounds hν
  let C := 3 + A
  let K := D*(6*C^3+6*C^2+6*C)
  have hC : 0 < C := by positivity
  have hD' := zero_lt_one.trans_le hD
  have hK : 0 ≤ K := by positivity
  refine ⟨1+K+3*C^2+3*C,by nlinarith only [hK,hC],fun t => ?_⟩
  let p (w : ℝ) := -3 - smooth ν (higher 1) (t+log w)/2
  let q (w : ℝ) := -(smooth ν (higher 2) (t+log w)/2)
  let r (w : ℝ) := -(smooth ν (higher 3) (t+log w)/2)
  let X (w : ℝ) := p w^2 - p w + q w
  have hp (w : ℝ) : |p w| ≤ C := by
    have h := abs_le.mp (hb 1 ⟨le_rfl,by decide⟩ (t+log w))
    exact abs_le.mpr ⟨by dsimp only [p,C]; linarith only [h.1,h.2,hA],
      by dsimp only [p,C]; linarith only [h.1,h.2,hA]⟩
  have hq (w : ℝ) : |q w| ≤ C := by
    have h := abs_le.mp (hb 2 ⟨by decide,by decide⟩ (t+log w))
    exact abs_le.mpr ⟨by dsimp only [q,C]; linarith only [h.1,h.2,hA],
      by dsimp only [q,C]; linarith only [h.1,h.2,hA]⟩
  have hr (w : ℝ) : |r w| ≤ C := by
    have h := abs_le.mp (hb 3 ⟨by decide,by decide⟩ (t+log w))
    exact abs_le.mpr ⟨by dsimp only [r,C]; linarith only [h.1,h.2,hA],
      by dsimp only [r,C]; linarith only [h.1,h.2,hA]⟩
  have dp {w : ℝ} (hw : 0 < w) : HasDerivAt p (q w/w) w :=
    (((higher_step hν 1 t hw).div_const 2).const_sub (-3)).congr_deriv (by dsimp only [q]; ring)
  have dq {w : ℝ} (hw : 0 < w) : HasDerivAt q (r w/w) w :=
    ((higher_step hν 2 t hw).div_const 2).neg.congr_deriv (by dsimp only [r]; ring)
  have d₀ {w : ℝ} (hw : 0 < w) : HasDerivAt (gain ν t) (gain ν t w * p w / w) w := by
    have h := ((((hasDerivAt_log hw.ne').const_mul 3).neg).add
      (((higher_step hν 0 t hw).const_sub (smooth ν bump t)).div_const 2)).exp
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hw] with v hv using gain_exp hv
    · rw [gain_exp hw]
      change exp (-(3*log w) + (smooth ν bump t - smooth ν bump (t+log w))/2) *
        (-(3*w⁻¹) + -(smooth ν (higher 1) (t+log w)/w)/2) = _
      dsimp only [p]
      field_simp
      ring
  have dX {w : ℝ} (hw : 0 < w) : HasDerivAt X ((2*p w-1)*(q w/w) + r w/w) w :=
    ((((dp hw).pow 2).sub (dp hw)).add (dq hw)).congr_deriv (by ring)
  have d₁ {w : ℝ} (hw : 0 < w) :
      HasDerivAt (fun w => gain ν t w * p w / w) (gain ν t w * X w / w^2) w := by
    refine (((d₀ hw).mul (dp hw)).div (hasDerivAt_id w) hw.ne').congr_deriv ?_
    dsimp only [X,id,Pi.mul_apply]
    field_simp
    ring
  have d₂ {w : ℝ} (hw : 0 < w) : HasDerivAt (fun w => gain ν t w * X w / w^2)
      (gain ν t w * (p w*X w - 2*X w + (2*p w-1)*q w + r w) / w^3) w := by
    refine (((d₀ hw).mul (dX hw)).div ((hasDerivAt_id w).pow 2) (pow_ne_zero 2 hw.ne')).congr_deriv ?_
    dsimp only [id,Pi.mul_apply,Pi.pow_apply]
    field_simp
    ring
  have hX (w : ℝ) : |X w| ≤ C^2+2*C := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hp w) 2
    rw [← abs_pow] at h
    exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h (hp w)))
      (hq w)).trans_eq (by ring))
  have hpos {w : ℝ} (hw : w ∈ Icc (1:ℝ) 2) : 0 < w := zero_lt_one.trans_le hw.1
  have hb₃ (w : ℝ) (hw : w ∈ Icc (1:ℝ) 2) :
      |gain ν t w * (p w*X w - 2*X w + (2*p w-1)*q w + r w) / w^3| ≤ K := by
    have hw' := hpos hw
    have h₁ : gain ν t w ≤ D := (hg t w hw.1).2.trans (mul_le_of_le_one_right hD'.le
      (inv_le_one_of_one_le₀ (one_le_pow₀ hw.1)))
    have h₂ : |p w*X w - 2*X w + (2*p w-1)*q w + r w| ≤ 6*C^3+6*C^2+6*C := by
      have e₁ : |p w*X w| ≤ C*(C^2+2*C) := by
        rw [abs_mul]; exact mul_le_mul (hp w) (hX w) (abs_nonneg _) hC.le
      have e₂ : |2*X w| ≤ 2*(C^2+2*C) := by
        rw [abs_mul,abs_two]; exact mul_le_mul_of_nonneg_left (hX w) two_pos.le
      have e₃ : |(2*p w-1)*q w| ≤ (2*C+1)*C := by
        rw [abs_mul]
        refine mul_le_mul ((abs_sub _ _).trans ?_) (hq w) (abs_nonneg _) (by positivity)
        rw [abs_mul,abs_two,abs_one]
        linarith only [hp w]
      calc
        _ ≤ |p w*X w| + |2*X w| + |(2*p w-1)*q w| + |r w| :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
        _ ≤ _ := by nlinarith only [e₁,e₂,e₃,hr w,hC,pow_pos hC 3]
    rw [abs_div,abs_mul,abs_of_pos (gain_pos hw'),abs_of_pos (pow_pos hw' 3)]
    refine (div_le_self (mul_nonneg (gain_pos hw').le (abs_nonneg _)) (one_le_pow₀ hw.1)).trans ?_
    exact mul_le_mul h₁ h₂ (abs_nonneg _) hD'.le
  refine ⟨p 1,X 1/2,(hp 1).trans (by nlinarith only [hK,hC]),?_,fun y hy => ?_⟩
  · rw [abs_div,abs_two]
    nlinarith only [hX 1,hK,hC]
  · have h := cubic hK (fun w hw => d₀ (hpos hw)) (fun w hw => d₁ (hpos hw))
      (fun w hw => d₂ (hpos hw)) hb₃ hy
    simp only [gain_one,one_mul,div_one,one_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hK,hC]) (pow_nonneg hy.1 3))

/-- On steady lengths the source decreases with the chord. -/
theorem gain_anti (hν : IsFreeBoundaryState betaChi ν) {L : ℝ}
    (h : ∀ l ∈ Icc 0 L, Steady ν (t+l)) : AntitoneOn (gain ν t) (Icc 1 (exp L)) := by
  have hpos {w : ℝ} (hw : w ∈ Icc 1 (exp L)) : 0 < w := zero_lt_one.trans_le hw.1
  let g (l : ℝ) := -(3*l) + (smooth ν bump t - smooth ν bump (t+l))/2
  have hd (l : ℝ) : HasDerivAt g (-3 - smooth ν (deriv bump) (t+l)/2) l := by
    have h₁ := (smooth_deriv hν bump_smooth bump_compact (t+l)).comp_const_add t l
    refine ((((hasDerivAt_id l).const_mul 3).neg).add ((h₁.const_sub _).div_const 2)).congr_deriv ?_
    ring
  have ha : AntitoneOn g (Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
      (fun l _ => (hd l).continuousAt.continuousWithinAt)
      (fun l _ => (hd l).differentiableAt.differentiableWithinAt) fun l hl => ?_
    rw [interior_Icc] at hl
    rw [(hd l).deriv]
    linarith only [(h l ⟨hl.1.le,hl.2.le⟩).1]
  intro u hu v hv huv
  rw [gain_exp (hpos hu),gain_exp (hpos hv),exp_le_exp]
  exact ha ⟨log_nonneg hu.1,(log_le_iff_le_exp (hpos hu)).mpr hu.2⟩
    ⟨log_nonneg hv.1,(log_le_iff_le_exp (hpos hv)).mpr hv.2⟩ (log_le_log (hpos hu) huv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
