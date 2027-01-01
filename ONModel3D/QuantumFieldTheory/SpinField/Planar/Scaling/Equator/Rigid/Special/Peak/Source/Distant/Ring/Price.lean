module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Guard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform scalar prices for all intermediate apertures. The
fixed lower endpoint absorbs the small-scale side of the power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

open Tail.Band (Guard Allow)
variable {R U N τ δ : ℝ}

def fee (C b : ℝ) := C*(64/b)^5

variable (hp : Primitive F.ν F.V (exp F.t) M τ C q a F.A)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : exp (-(τ*M)) ≤ b/64)
    (ht : 5 ≤ b/64*exp F.t) (ha : 0 < a) (hc : 0 ≤ C)
    (hq : q ∈ Icc 0 δ) (hd : δ ∈ Ioc (0:ℝ) 1)

include hb hq hd in
theorem power (hu : b ≤ u) :
    max ((u/64)^q) ((u/64)^(-q)) ≤ (64/b)^2*u^δ := by
  have h₁ := hb.1
  have h₂ := h₁.trans_le hu
  have h₃ : 1 ≤ 64/b := (one_le_div h₁).mpr (by linarith only [hb.2])
  have h₄ : 1 ≤ (64/b)*u^δ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h₁]
    have hh := Real.rpow_le_rpow h₁.le hu hd.1.le
    have hh' : b ≤ b^δ := by simpa only [rpow_one] using (rpow_le_rpow_of_exponent_ge h₁ hb.2 hd.2)
    linarith only [h₁,hh,hh']
  have h₅ : 64/b ≤ (64/b)^2*u^δ := by
    rw [sq,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) h₄
  refine max_le ?_ ?_
  · rcases le_total (u/64) 1 with hh|hh
    · exact (rpow_le_one (by positivity) hh hq.1).trans (h₃.trans h₅)
    exact ((rpow_le_rpow_of_exponent_le hh hq.2).trans (rpow_le_rpow
      (by positivity) (show u/64 ≤ u by linarith only [h₂]) hd.1.le)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₃))
  rw [rpow_neg (by positivity : 0 ≤ u/64),← inv_rpow (by positivity)]
  have hi : (u/64)⁻¹ ≤ 64/b := by
    rw [inv_div]
    exact div_le_div_of_nonneg_left (by norm_num) h₁ hu
  exact ((rpow_le_rpow (by positivity) hi hq.1).trans (rpow_le_rpow_of_exponent_le h₃
    (hq.2.trans hd.2))).trans (by rwa [rpow_one])

include hp hb hl ht ha hc hq hd in
theorem guard (hu : b ≤ u) (hv : u ≤ exp (τ*M)) :
    Guard F u F.A (fee C b * a * u^δ) := by
  have hb' := hb.1
  have hu' := hb'.trans_le hu
  have hm : u/64 ∈ Icc (exp (-(τ*M))) (exp (τ*M)) :=
    ⟨hl.trans (by linarith only [hu]),by linarith only [hu',hv]⟩
  have hx : 5 ≤ u/64*exp F.t :=
    ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hu]) (exp_pos _).le)
  have hr := (hp.reading _ hm).mono (half_le_self (by linarith only [hx] : 0 ≤ u/64*exp F.t))
  refine ⟨Nat.le_floor (by norm_num; exact hx),hr.bounded,hr.support,?_⟩
  have hh : max 1 u ≤ (64/b)*(u/64) := by
    rw [div_mul_div_comm]
    refine max_le ?_ ?_
    · rw [le_div_iff₀ (by positivity)]
      linarith only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_of_le_one_right hu'.le hb.2]
  have h := (hp.price _ hm).trans (mul_le_mul_of_nonneg_left (power hb hq hd hu) (by positivity))
  refine (mul_le_mul h (pow_le_pow_left₀ (by positivity) hh 3)
    (by positivity) (by positivity)).trans_eq ?_
  unfold fee
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
