module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Rectangle

/-! # Inward normals for straight endpoints

A horizontal displacement controls the slope-one graph charts.
At a fixed wall multiplication by a signed imaginary unit interchanges
the normal and the tangential coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ u v t d : ℝ} {x y z : ℂ} {A C T : Set ℂ}

def roof (s : ℝ) (A C T : Set ℂ) (u t : ℝ)
    (hc : ∀ z : ℂ, Close (2*ρ*s) z ⟨u,t*u⟩ →
      (z ∈ C ↔ z.im < t*z.re) ∧ z ∉ A ∪ T) :
    Port s A C T := by
  let v := Complex.mk (-1) t
  have hv : v ≠ 0 := fun he => by
    have := congrArg Complex.re he
    norm_num [v] at this
  have hh := norm_pos_iff.mpr hv
  refine ⟨⟨u,t*u⟩,‖v‖⁻¹ • v,?_,?_,fun z hz => (hc z (close_of_norm hz)).2⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),inv_mul_cancel₀ hh.ne']
  intro z hz
  rw [(hc z (close_of_norm hz)).1,mul_smul_comm,Complex.smul_im,smul_eq_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr hh)]
  simp only [v,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  constructor <;> intro h <;> linarith only [h]

def west (s : ℝ) (A C T : Set ℂ) (u v : ℝ)
    (hc : ∀ z : ℂ, Close (2*ρ*s) z ⟨u,v⟩ →
      (z ∈ C ↔ u < z.re) ∧ z ∉ A ∪ T) : Port s A C T where
  p := ⟨u,v⟩
  e := Complex.I
  unit := Complex.norm_I
  localC z hz := by
    rw [(hc z (close_of_norm hz)).1,Complex.mul_I_im,Complex.sub_re,sub_pos]
  localAT z hz := (hc z (close_of_norm hz)).2

def east (s : ℝ) (A C T : Set ℂ) (u v : ℝ)
    (hc : ∀ z : ℂ, Close (2*ρ*s) z ⟨u,v⟩ →
      (z ∈ C ↔ z.re < u) ∧ z ∉ A ∪ T) : Port s A C T where
  p := ⟨u,v⟩
  e := -Complex.I
  unit := (norm_neg _).trans Complex.norm_I
  localC z hz := by
    rw [(hc z (close_of_norm hz)).1,mul_neg,Complex.neg_im,Complex.mul_I_im,
      Complex.sub_re,neg_pos,sub_neg]
  localAT z hz := (hc z (close_of_norm hz)).2

theorem cover_gap (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1/8000) (hs : 0 < s) :
    0 < gap q₀ s/1000 ∧ gap q₀ s/1000 < s/1000000 := by
  unfold gap ρ
  constructor
  · positivity
  linarith only [mul_le_mul_of_nonneg_right hq₁ hs.le,hs]

theorem caught {u v : ℝ} (hd : 0 < d) (he : d = gap q₀ s/1000)
    (hx : |x.re-u| ≤ 4*d) (hy : |x.im-v| ≤ 4*d) : ‖x - Complex.mk u v‖ < gap q₀ s := by
  refine (norm_bound _ _).trans_lt ?_
  change |x.re-u| + |x.im-v| < _
  linarith only [hd,he,hx,hy]

theorem separated (p p' : ℂ) (h : 6*ρ*s ≤ p'.re - p.re) : 6*ρ*s ≤ ‖p-p'‖ := by
  rw [norm_sub_rev]
  exact h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (p'-p)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
