module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular label is stable throughout a narrow wing. In the normalized line coordinates the two labels give opposite signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

variable {p q w z : ℂ}

private theorem sign_test {a b : ℂ} {u : ℝ}
    (hb : b.im = 0) (hu : 0 ≤ u) (hs : u ≤ 1/16) (he : dist a b ≤ 4*u*‖a‖) :
    ‖a‖ ≤ 2*|a.re| ∧ |a.im| ≤ 8*u*|a.re| ∧ (0 < a.re ↔ 0 < b.re) := by
  rw [dist_eq_norm] at he
  have hi := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_im,hb,sub_zero] at hi
  have hr := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re] at hr
  have ht := mul_le_mul_of_nonneg_right hs (norm_nonneg a)
  have h : ‖a‖ ≤ 2*|a.re| := by
    linarith only [hi,ht,Complex.norm_le_abs_re_add_abs_im a,norm_nonneg a]
  refine ⟨h,hi.trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*u)).trans_eq
    (by ring)),?_⟩
  have h₁ := (abs_le.mp hr).1
  have h₂ := (abs_le.mp hr).2
  constructor
  · intro ha
    rw [abs_of_pos ha] at h
    linarith only [h,ht,h₂,ha]
  · intro hb'
    by_contra! ha
    rw [abs_of_nonpos ha] at h
    linarith only [h,ht,h₁,hb',ha]

variable (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q)
    (hu : 0 ≤ C*h) (hs : C*h ≤ 1/16)

include hp hq hne hu hs in
theorem wing_test (hz : z ∈ wing p q C h) (hzp : z ≠ p) :
    ‖develop p q z‖ ≤ 2*|(develop p q z).re| ∧
    |(develop p q z).im| ≤ 8*(C*h)*|(develop p q z).re| ∧
    (0 < (develop p q z).re ↔ ‖z‖⁻¹ • z ∈ arc p q) := by
  have hz₀ : z ≠ 0 := by
    rintro rfl
    have he : |‖(0 : ℂ)‖-1| ≤ C*h*min (dist p 0) (dist q 0) := hz
    rw [norm_zero,zero_sub,abs_neg,abs_one,dist_zero_right,dist_zero_right,hp,hq,
      min_self,mul_one] at he
    linarith only [he,hs]
  obtain ⟨hw,he⟩ := ratio_error hu (by linarith only [hs]) hp hne hzp
    (w := ‖z‖⁻¹ • z) (by rw [radial_distance hz₀]; exact hz)
  have hw' : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_pos_iff.mpr hz₀).ne']
  rw [← develop_pos hp hq hne hw' hw]
  exact sign_test (develop_real hp hq hne hw' hw) hu hs he

include hp hq hne hu hs in
theorem wing_second (hz : z ∈ second p q C h) (hzp : z ≠ p) :
    develop p q z ∈ rear (8*(C*h)) := by
  have h := wing_test hp hq hne hu hs hz.1 hzp
  exact ⟨not_lt.mp (mt h.2.2.mp hz.2),h.2.1⟩

include hp hq hne hu hs in
theorem wing_first (hc : 0 < c) (hh : 0 < h) (hz : z ∈ first p q C c h) :
    develop p q z ∈ right (c/8*h) ((4/c)/h) (8*(C*h)) := by
  have h₁ := hz.2.1.trans (min_le_left _ _)
  have h₂ := hz.2.1.trans (min_le_right _ _)
  have hd : 0 < dist p z := (mul_pos hc hh).trans_le h₁
  have hzp := (dist_pos.mp hd).symm
  obtain ⟨hn,hi,ha⟩ := wing_test hp hq hne hu hs hz.1 hzp
  have hr := ha.mpr hz.2.2
  rw [abs_of_pos hr,develop_norm hp hne hzp] at hn
  have hpz : dist p z ≤ 1 + ‖z‖ := by
    simpa only [dist_zero_right,dist_zero_left,hp] using dist_triangle p 0 z
  have hqz : dist q z ≤ 1 + ‖z‖ := by
    simpa only [dist_zero_right,dist_zero_left,hq] using dist_triangle q 0 z
  have he := (show |‖z‖-1| ≤ C*h*min (dist p z) (dist q z) from hz.1).trans
    (mul_le_mul_of_nonneg_left (min_le_left ..) hu)
  have ht : ‖z‖ ≤ 3 := by
    linarith only [he,le_abs_self (‖z‖-1),hpz,mul_le_mul_of_nonneg_right hs hd.le]
  refine ⟨?_,?_,hi⟩
  · have he := (div_le_iff₀ hd).mp hn
    linarith only [he,h₂,mul_le_mul_of_nonneg_left (hpz.trans
      (by linarith only [ht] : 1+‖z‖ ≤ 4)) hr.le]
  refine ((Complex.re_le_norm _).trans_eq (develop_norm hp hne hzp)).trans ?_
  rw [div_div,div_le_div_iff₀ hd (mul_pos hc hh)]
  linarith only [mul_le_mul_of_nonneg_right (hqz.trans
    (by linarith only [ht] : 1+‖z‖ ≤ 4)) (mul_pos hc hh).le,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
