module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A single-site test bounds the change of the central arm on doubling the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label

open MeasureTheory StatisticalMechanics Filter
open Critical (mem_box_norm)
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (FreeReference axial_arm eight_leg)
open NonGaussian (betaChi)
open Thermal.Dose (arm)
open Recovery.Layer.Match

variable {ν : State} {α C K A B : ℝ}

private theorem arm_upper (r : Rates ν K A B) (g : Growth ν α C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ d : ℕ in atTop, arm betaChi (box d) 0 ≤ H * leg ν d := by
  classical
  let w : Site → ℝ := fun x => if x = 0 then 1 else 0
  let F := Recovery.Layer.Match.magnetic (box 1) w
  let M := ∫ σ, |F 0 σ| ∂ν.toMeasure
  have hM : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  have hk := zero_lt_one.trans_le r.constant
  have h₁ := leg_pos g.free 1
  refine ⟨K*M / leg ν 1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16*K^2*C)] with d hd he
  have h : 16*K^2*C ≤ (d:ℝ)/(1:ℕ) := by simpa using he
  have hs := Critical.Cut.box_subset hd
  have hμ := (FreeReference.full g.free (box d)).inside _ hs
  have hw := full_wire g (le_refl 1) hd h (r.magnetic 0 1 d le_rfl hd)
  have hp := leg_pos g.free d
  have hu := first_upper hμ.window hs (VectorTest.magnetic _ w)
    (fun x => hw x 0) (by positivity) (le_refl M)
  have hz : (0 : Site) ∈ box 1 := mem_box_norm.mpr (by simp)
  have hr : response betaChi (box d) F = arm betaChi (box d) 0 := by
    simp [F,magnetic_response,w,hz]
  rw [← hr]
  exact (le_abs_self _).trans (hu.trans_eq (by ring))

theorem arm_doubling (r : Rates ν K A B) (g : Growth ν α C) :
    ∃ H : ℝ, ∀ᶠ d : ℕ in atTop, ∀ D : ℕ, D ≤ 2*d →
      arm betaChi (box d) 0 ≤ H * arm betaChi (box D) 0 := by
  obtain ⟨H,hH,h⟩ := arm_upper r g
  have hc := g.constant_pos
  refine ⟨H * (64*C),?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with d hd hd' D hD
  have hl : leg ν (8*d) / 2 ≤ arm betaChi (box D) 0 :=
    axial_arm g.free (by omega)
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left ((eight_leg g hd').trans
    (by linarith only [mul_le_mul_of_nonneg_left hl hc.le])) hH)

private theorem small_step {q : ℕ} {u : ℕ → ℝ} {F : ℝ} (hq : 0 < q) (hF : 0 < F)
    (h : u q ≤ F^q * u (2*q)) :
    ∃ n, q ≤ n ∧ n < 2*q ∧ u n ≤ F * u (n+1) := by
  by_contra! hbad
  have step (k : ℕ) (hk : k+1 ≤ q) : F^(k+1) * u (q+(k+1)) < u q := by
    induction k with
    | zero => simpa using hbad q le_rfl (by omega)
    | succ k ih =>
      rw [pow_succ,mul_assoc,← Nat.add_assoc q]
      exact (mul_lt_mul_of_pos_left (hbad (q+(k+1)) (by omega) (by omega))
        (pow_pos hF _)).trans (ih (by omega))
  have he := step (q-1) (by omega)
  rw [Nat.sub_add_cancel hq,← two_mul] at he
  exact (not_lt_of_ge h) he

/-- Find a pair of nearly equal arms separated by two cell radii. -/
theorem smooth_radius (r : Rates ν K A B) (g : Growth ν α C) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ q : ℕ in atTop, ∀ l : ℕ, 1 ≤ l →
      ∃ n, q ≤ n ∧ n < 2*q ∧ arm betaChi (box ((2*n+1)*l)) 0 ≤
        (1+ζ) * arm betaChi (box ((2*(n+1)+1)*l)) 0 := by
  obtain ⟨H,h⟩ := arm_doubling r g
  obtain ⟨d₀,hd⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop d₀,
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1+ζ by linarith)).eventually_ge_atTop H]
    with q hq hq' hp l hl
  let u := fun n : ℕ => arm betaChi (box ((2*n+1)*l)) 0
  apply small_step (u := u) hq (by positivity : 0 < 1+ζ)
  have h₀ : d₀ ≤ (2*q+1)*l := le_trans (by omega : d₀ ≤ 2*q+1) (Nat.le_mul_of_pos_right _ hl)
  have h₁ : (2*(2*q)+1)*l ≤ 2*((2*q+1)*l) := by
    rw [← mul_assoc 2 (2*q+1)]
    exact Nat.mul_le_mul_right l (by omega : 2*(2*q)+1 ≤ 2*(2*q+1))
  exact (hd _ h₀ _ h₁).trans (mul_le_mul_of_nonneg_right hp
    (Thermal.Dose.arm_nonneg NonGaussian.Threshold.betaChi_pos.le (mem_box_norm.mpr (by rw [norm_zero]; positivity))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label
end
