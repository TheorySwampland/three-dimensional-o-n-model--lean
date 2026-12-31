module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The enlargement error and the magnetic term both carry the
same exponent at a proportional radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

variable {ν : State} {F : Frame} {T : Rate F.ν} {B C K H σ r q x a η μ δ G : ℝ}
    {P : Pricing F.ν B} {z : Site} {ω : Point 2 → ℝ}

def restoreUnit {B : ℝ} (P : Pricing ν B) (T : Rate ν) (C K H σ G η μ δ : ℝ) :=
  Short.fee P T C K H σ * (δ^(-(3/4+η)) + 1) +
    B*P.magnetic*countUnit T C G η μ*δ^(-(3/4:ℝ))

theorem residual_bound (T : Rate ν) (hr : r ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hq : q ≤ η) (hη : 0 < η) (hx : exp (-(x/8)) ≤ a) :
    RadiusBound r ((δ^(-(3/4+η))+1)*a) (-(3/4+η)) (Short.residual T a q x (δ*r)) := by
  have ha := (exp_pos _).le.trans hx
  have hr' := mul_pos hd.1 hr.1
  have hu := (mul_le_of_le_one_left hr.1.le hd.2).trans hr.2
  have he := (RadiusBound.scale hr.1 hd.1.le (-(3/4+η))).left ha
  have h₁ := he.of_le (by positivity : 0 ≤ a*(δ*r)^(-(q+T.β))) (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hr' hu (by linarith only [hq,T.power.2])) ha)
  have h₂ := (RadiusBound.constant r ha).of_le (exp_pos _).le hx
  exact (h₁.add (h₂.weaken hr (by linarith only [hη]))).change (by ring) rfl

theorem restore_bound (hr : r ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hm : μ ∈ Ioc (0:ℝ) δ) (hq : q ≤ η) (hη : 0 < η) (hx : exp (-(x/8)) ≤ a)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 < K) (hH : 0 ≤ H) (hσ : 0 < σ)
    (hc : RadiusBound r (countUnit T C G η μ * a) (-η) |F.correction (μ*r) z ω|) :
    RadiusBound r (restoreUnit P T C K H σ G η μ δ * a) (-(3/4+η))
      (F.changeCost P T C K H σ a q x (δ*r) (μ*r) +
        B * P.magnetic * |F.correction (μ*r) z ω| * (δ*r)^(-(3/4:ℝ))) := by
  have hf := Short.fee_nonneg P T hB hC hK hH hσ
  have h₁ := (residual_bound T hr hd hq hη hx).left hf
  have hs := div_pos (mul_pos hm.1 hr.1) (mul_pos hd.1 hr.1)
  have hw := rpow_le_one hs.le ((div_le_one (mul_pos hd.1 hr.1)).mpr
    (mul_le_mul_of_nonneg_right hm.2 hr.1.le)) (half_pos hσ).le
  have h₂ := h₁.of_le (mul_nonneg h₁.nonneg (rpow_pos_of_pos hs _).le)
    (mul_le_of_le_one_right h₁.nonneg hw)
  have h₃ := (hc.left (mul_nonneg hB P.magnetic_pos.le)).mul
    (RadiusBound.scale hr.1 hd.1.le (-(3/4:ℝ))) hr.1
  exact (h₂.add (h₃.change rfl (by ring))).change (by unfold restoreUnit; ring) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
