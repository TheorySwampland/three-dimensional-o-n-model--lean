module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Posted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common seventh-power price covers the scalar projection
and the last direct point at smoothing radius l squared. Only
one power of the aperture is spent on the counterterm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing Rate)
open Equator.Quiet.Profile (Count)
open Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame}
    {a l r v d B C q x D m : ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {ω : Point 2 → ℝ} {z : Site}

def magnetic (P : Pricing ν B) := P.A*P.K+P.L+1

def budget (P : Pricing ν B) (C D : ℝ) :=
  P.A*(64^4*C) + 2*B*D*magnetic P

theorem magnetic_pos (P : Pricing ν B) : 0 < magnetic P :=
  add_pos (add_pos (mul_pos P.wall.pos P.spin.positive) P.sensor.positive) one_pos

theorem spin_le (h : F.Ready P r) :
    bill F P r (F.point 0) ≤ magnetic P * r^(-(6:ℝ)) := by
  have h₁ := (h.point ⟨h.room,le_rfl⟩).2.2
  have h₂ := rpow_le_rpow_of_exponent_ge h.positive (by linarith only [h.small] : r ≤ 1)
    (by norm_num : -(6:ℝ) ≤ -(3/4:ℝ))
  refine (mul_le_mul_of_nonneg_left h₁ P.wall.pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (by unfold magnetic; linarith only [P.sensor.positive])
    h₂ (rpow_nonneg h.positive.le _) (magnetic_pos P).le

theorem sensor_le (h : F.Ready P r) (he : F.ρ = r^2) :
    sensorPrice F (P.L+1) ≤ magnetic P * r^(-(6:ℝ)) := by
  have hm := mul_pos P.wall.pos P.spin.positive
  have hr : r^(-(6:ℝ)) = ((r^2)^3)⁻¹ := by
    rw [Real.rpow_neg h.positive.le,← pow_mul]
    norm_num
  rw [sensorPrice,he,hr,mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold magnetic; linarith only [hm])
    (inv_nonneg.mpr (pow_nonneg (sq_nonneg _) _))

theorem budget_le (h : F.Ready P v) (hp : F.Transition T v v C a q x) (ha : 0 < a)
    (hr : 0 < r) (hv : r ≤ v) (hB : 0 ≤ B) (hm : m ≤ magnetic P * r^(-(6:ℝ)))
    (hm' : 0 ≤ m) (hc : |F.correction v z ω/a| ≤ D * r^(-(1:ℝ))) :
    bill F P v (a⁻¹ • F.A) + 2*B * |F.correction v z ω/a| * m ≤
      budget P C D * r^(-(7:ℝ)) := by
  rw [budget,add_mul]
  refine add_le_add (bill_bulk h hp ha hr hv) ?_
  have hh := (abs_nonneg _).trans hc
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*B))
    hm hm' (by positivity)).trans_eq ?_
  rw [show r^(-(7:ℝ)) = r^(-(1:ℝ))*r^(-(6:ℝ)) by rw [← rpow_add hr]; norm_num]
  ring

theorem actual_leg (h : F.Ready P l) (he : F.ρ = l^2) (hv : v ∈ Icc l d) (hs : 8*d ≤ 1)
    (hp : F.Transition T v v C a q x) (ha : 0 < a) (hB : 0 ≤ B)
    (hc : |F.correction v z ω/a| ≤ D * l^(-(1:ℝ))) :
    Leg F P d z (actual F a v z ω) (budget P C D * l^(-(7:ℝ))) := by
  have h₀ := h.extend hv.1 (by linarith only [hv.2,hs])
  have h₁ : Posted F P d z (fun _ => F.point (F.position z)) (sensorPrice F (P.L+1)) :=
    ⟨_,hv.1.trans hv.2,h,.sensor _⟩
  exact ⟨_,_,_,_,_,post_bulk h₀ hv.2 hp z,h₁,
    budget_le h₀ hp ha h.positive hv.1 hB (sensor_le h he) h₁.nonneg hc,actual_eq F a v z ω⟩

theorem corrected_leg (h : F.Ready P r) (hv : v ∈ Icc r d) (hs : 8*d ≤ 1)
    (hp : F.Transition T v v C a q x) (ha : 0 < a) (hB : 0 ≤ B)
    (hc : |F.correction v z ω/a| ≤ D * r^(-(1:ℝ))) :
    Leg F P d z (corrected F a v r z ω) (budget P C D * r^(-(7:ℝ))) := by
  have h₀ := h.extend hv.1 (by linarith only [hv.2,hs])
  have h₁ := post_spin h (hv.1.trans hv.2) z
  exact ⟨_,_,_,_,_,post_bulk h₀ hv.2 hp z,h₁,
    budget_le h₀ hp ha h.positive hv.1 hB (spin_le h) h₁.nonneg hc,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
