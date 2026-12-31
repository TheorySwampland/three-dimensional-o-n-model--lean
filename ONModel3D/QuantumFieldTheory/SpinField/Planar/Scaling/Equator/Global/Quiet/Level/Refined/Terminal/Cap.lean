module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Nearest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two end caps have quadratic radial depth and linear tangential extent, uniformly in the latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Filter Metric Real
open Physical (arc thickness)
open UniqueCFT.Entropy.Sweep
open ArcLoop (projection distance_sq)
open scoped Classical Topology

variable {z w : ℂ} {s t h κ r : ℝ}

def tip (κ : ℝ) (b : Bool) : ℂ := if b then 1 + (thickness κ:ℂ) else 1 - (thickness κ:ℂ)

theorem axial (hk : κ ∈ Ioo (1:ℝ) 2)
    (hz : z ∈ arc 0 h κ) (he : z ∉ ends κ h) :
    |abs (z.re-1) - thickness κ| ≤ 12*h^2 := by
  have hy := pow_le_pow_left₀ (abs_nonneg _) (transverse hk hz he) 2
  rw [sq_abs] at hy
  have ht := (Strong.thickness_bounds hk).1
  have hd := pow_le_pow_left₀ (Physical.gap_one hk).pos.le (outside he).1 2
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero] at hd
  refine abs_le.mpr ⟨?_,?_⟩
  · have hs := sq_abs (z.re-1)
    have hp := mul_le_mul_of_nonneg_right ht.le (sq_nonneg h)
    have hm := mul_nonneg (abs_nonneg (z.re-1)) (sq_nonneg h)
    apply le_of_mul_le_mul_right _ (show 0 < thickness κ+|z.re-1| from
      add_pos_of_pos_of_nonneg (Physical.gap_one hk).pos (abs_nonneg _))
    linarith only [hy,hd,hs,hp,hm]
  obtain ⟨s,hs,hs'⟩ := ArcLoop.mem.mp hz
  rw [dist_eq_norm] at hs'
  have hr := (Complex.abs_re_le_norm _).trans hs'.le
  rw [Complex.sub_re,ArcLoop.orbit_re,one_mul] at hr
  have hh := pow_le_pow_left₀ hs.1 hs.2 2
  rcases abs_le.mp hr with ⟨h₁,h₂⟩
  apply sub_le_iff_le_add.mpr
  exact abs_le.mpr ⟨by linarith only [h₁,one_sub_sq_div_two_le_cos (x := s),hh,sq_nonneg h],
    by linarith only [h₂,cos_le_one s,sq_nonneg h]⟩

def cap (κ h : ℝ) (b : Bool) : Set ℂ :=
  {z | |(z-tip κ b).re| ≤ 12*h^2 ∧ |z.im| ≤ 2*h}

theorem located (hk : κ ∈ Ioo (1:ℝ) 2)
    (hz : z ∈ arc 0 h κ) (he : z ∉ ends κ h) :
    ∃ b, z ∈ cap κ h b := by
  have ha := axial hk hz he
  have ht := transverse hk hz he
  rcases le_total 1 z.re with hl|hl
  · refine ⟨true,?_,ht⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at ha
    simpa only [tip,ite_true,Complex.sub_re,Complex.add_re,Complex.one_re,
      Complex.ofReal_re,sub_add_eq_sub_sub] using ha
  refine ⟨false,?_,ht⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hl),← abs_neg] at ha
  simp only [tip,Bool.false_eq_true,ite_false,Complex.sub_re,Complex.one_re,Complex.ofReal_re]
  rwa [show z.re-(1-thickness κ) = -(-(z.re-1)-thickness κ) by ring]

theorem cap_near (hh : h ≤ 1/12) (b : Bool) (hz : z ∈ cap κ h b) :
    dist z (tip κ b) ≤ 3*h := by
  have hp := (abs_nonneg _).trans hz.2
  have h₁ : (tip κ b).im = 0 := by cases b <;> simp [tip]
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_im,h₁,sub_zero]
  linarith only [hz.1,hz.2,mul_le_mul_of_nonneg_right hh
    (show 0 ≤ h by linarith only [hp])]

theorem apart (hk : κ ∈ Ioo (1:ℝ) 2) : 2/3 < dist (tip κ true) (tip κ false) := by
  have ht := (Strong.thickness_bounds hk).1
  rw [dist_eq_norm]
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  simp only [tip,ite_true,Bool.false_eq_true,ite_false,Complex.sub_re,Complex.add_re,
    Complex.one_re,Complex.ofReal_re]
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
