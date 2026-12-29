module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Quarter.Comparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparing the diagonal and the split mean

The order error can blow up at either endpoint. One comparison of
the original mean with the diagonal and two with the fourfold mean
suffice for the absolute deviation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Quarter

open MeasureTheory Set Real Potential.Slide

def K (p : ℝ) := 1 + 6/(1-p)

variable {F : ℝ → ℝ → ℝ} {p b C : ℝ}

theorem K_nonneg (_hp : 0 < p) (hp' : p < 1) : 0 ≤ K p :=
  add_nonneg zero_le_one (div_nonneg (by norm_num) (sub_nonneg.mpr hp'.le))

private theorem loss (hp' : p < 1) (hC : 0 ≤ C) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume 0 1 ∧
      (∫ t in (0:ℝ)..1, G t) = C * (1/(1-p) + 1/(1-p)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, C*(min t (1-t))^(-p) ≤ G t := by
  have he : -1 < -p := by linarith
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) he
  have hj : IntervalIntegrable (fun t => (1-t)^(-p)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using (hi.comp_sub_left 1).symm
  refine ⟨fun t => C*(t^(-p)+(1-t)^(-p)),(hi.add hj).const_mul _,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj,
      intervalIntegral.integral_comp_sub_left (fun z => z^(-p)) 1,sub_self,sub_zero,
      integral_rpow (.inl he),zero_rpow (by linarith : -p + 1 ≠ 0),one_rpow,sub_zero,
      neg_add_eq_sub]
  · intro t ht
    apply mul_le_mul_of_nonneg_left _ hC
    rcases le_total t (1-t) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (rpow_nonneg ht.1.le _)

theorem bound (_hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (hC : 0 ≤ C)
    (hi : ∀ u ∈ Ioc 0 (4*b), IntervalIntegrable (splitForce F u) volume 0 1)
    (hm : ∀ a c u v : ℝ, 0 < a → 0 < c → a ≤ u → c ≤ v → u ≤ 4*b → v ≤ 4*b →
      F a c - F u v ≤ C*(min a c/b)^(-p)) :
    |F b b - mean F b| ≤ 2*(mean F (4*b) - mean F b) + K p*C := by
  have hb' : b ≤ 4*b := by linarith only [hb]
  have hi₁ := hi b ⟨hb,hb'⟩
  have hi₄ := hi (4*b) ⟨by positivity,le_rfl⟩
  obtain ⟨G,hg,he,hw⟩ := loss hp' hC
  let H := fun t => splitForce F b t - G t
  have hh : IntervalIntegrable H volume 0 1 := hi₁.sub hg
  have hs (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (u v : ℝ) (hl : b*t ≤ u) (hr : b*(1-t) ≤ v)
      (hu : u ≤ 4*b) (hv : v ≤ 4*b) : H t ≤ F u v := by
    have h := hm _ _ u v (mul_pos hb ht.1) (mul_pos hb (sub_pos.mpr ht.2)) hl hr hu hv
    rw [← mul_min_of_nonneg _ _ hb.le,mul_div_cancel_left₀ _ hb.ne'] at h
    exact sub_le_comm.mp (h.trans (hw t ht))
  have hm' (u v : ℝ) (hu : b ≤ u) (hv : b ≤ v) (hu' : u ≤ 4*b) (hv' : v ≤ 4*b) :
      F b b - C ≤ F u v := by
    have h := hm b b u v hb hb hu hv hu' hv'
    rw [min_self,div_self hb.ne',one_rpow,mul_one] at h
    exact sub_le_comm.mp h
  have h₁ := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hh
    (intervalIntegrable_const (c := F b b)) (fun t ht => hs _ ht _ _
      (mul_le_of_le_one_right hb.le ht.2.le)
      (mul_le_of_le_one_right hb.le (sub_le_self _ ht.1.le)) hb' hb')
  have h₂ := comparison hb hi₄ hh hs hm'
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at h₁
  dsimp only [H] at h₁ h₂
  rw [intervalIntegral.integral_sub hi₁ hg,he] at h₁ h₂
  have hc := mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hp'.le)) hC
  unfold mean at h₂ ⊢
  rw [K, ← mul_one_div 6 (1-p)]
  exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₂,hc]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Quarter
end
