module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Shift a marked scalar while keeping its magnetic subtraction
at the original center. The spin displacement is strictly cheaper
than the allowed power gain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed Real
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single
open Thermal.Exclusion.Wall.Prediction (pin)
open QFTInfra.LatticeMaximalCorrelation (shift shift_sub shift_smul)
open Current.Lattice.Sector (shift_prediction box_real)

variable {ν : State} {α C H L γ : ℝ} {l q R : ℕ} {X : Observable} {z : Site}

private theorem price_near (a : Growth ν γ H) (hα : 0 < α) (hl : 1 ≤ l) (hq : l ≤ q)
    (hr : q ≤ R) (hR : R ≤ 32*q) :
    leg ν q * gain α l q ≤ (H*32*32^α) * (leg ν R * gain α l R) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (hl.trans hq)
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr ((hl.trans hq).trans hr)
  have hv : (R:ℝ)/q ≤ 32 := (div_le_iff₀ hq').mpr (by exact_mod_cast hR)
  have h₁ := (leg_le a (hl.trans hq) hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv a.constant_pos.le)
      (leg_pos a.free R).le)
  have h₂ : gain α l q ≤ 32^α * gain α l R := by
    rw [gain,gain,← mul_rpow (by norm_num) (by positivity)]
    refine rpow_le_rpow (by positivity) ?_ hα.le
    rw [← mul_div_assoc,div_le_div_iff₀ hq' hr',mul_assoc 32]
    have ht : (R:ℝ) ≤ 32*q := by exact_mod_cast hR
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg l)).trans_eq (by ring)
  have hH := a.constant_pos
  exact (mul_le_mul h₁ h₂ (gain_pos α hl (hl.trans hq)).le
    (mul_nonneg (by positivity) (leg_pos a.free R).le)).trans_eq (by ring)

private theorem shift_remainder (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) :
    ∃ B > (0:ℝ), ∀ {l R : ℕ} {z : Site} {X : Observable} {L : ℝ},
      1 ≤ l → 16*l ≤ R → z ∈ box l → Local ν α l X L → ∀ i,
        prediction (shift z (mark X i - beta ν X • spin i)) R ≤
          B*L * leg ν R * gain α l R := by
  obtain ⟨γ,H,a⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨D,hD,hp⟩ := pin Current.bounded_twist
  have hH := a.constant_pos
  refine ⟨D*(H*32*32^α),by positivity,?_⟩
  intro l R z X L hl hr hz h i
  let q := R / 16
  have hq : l ≤ q := by unfold q; omega
  have hv : ‖z‖ + ((4*q:ℕ):ℝ) ≤ ((R-1:ℕ):ℝ) := by
    have h₁ : l+4*q ≤ R-1 := by unfold q; omega
    exact (add_le_add (box_real.mp hz) le_rfl).trans (by exact_mod_cast h₁)
  have hs : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  have he := shift_prediction hD hp ((mark_bound h.scalar.bounded i).sub (hs.smul (beta ν X)))
    (hl.trans hq) (spin_support (mark_support h.support i) hq _ i) hv (by omega)
  have hn := price_near a hα hl hq (Nat.div_le_self R 16) (by unfold q; omega)
  have h₁ := h.outer q hq i
  rw [mul_assoc] at h₁
  exact he.trans ((mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left hn h.nonneg)) hD.le).trans_eq (by ring))

theorem Axis.push (a : Axis ν α C) :
    ∃ B > (0:ℝ), ∃ c : ℕ, 16 ≤ c ∧ ∀ {l R : ℕ} {z : Site} {X : Observable} {L : ℝ},
      1 ≤ l → c*l ≤ R → z ∈ box l → Local ν α l X L → ∀ i,
        prediction (shift z (mark X i) - beta ν X • spin i) R ≤
          B*L * leg ν R * Selection.Observation.Estimate.Single.gain α l R := by
  obtain ⟨B,hB,h⟩ := shift_remainder a.free a.gain
  obtain ⟨D,hD,c,hc,hs⟩ := spin_step a.free
  refine ⟨B+D,add_pos hB hD,max 16 c,le_max_left ..,?_⟩
  intro l R z X L hl hr hz hx i
  have hr₁ := (Nat.mul_le_mul_right l (le_max_left 16 c)).trans hr
  have hr₂ := (Nat.mul_le_mul_right l (le_max_right 16 c)).trans hr
  have hr₃ : l ≤ R := by omega
  have hu := h hl hr₁ hz hx i
  have h₀ : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  have hb : IsBoundedObservable (shift z (mark X i - beta ν X • spin i)) :=
    ((mark_bound hx.scalar.bounded i).sub (h₀.smul (beta ν X))).translate z
  have hd : IsBoundedObservable (beta ν X • (shift z (spin i)-spin i)) :=
    ((h₀.translate z).sub h₀).smul (beta ν X)
  have he : shift z (mark X i) - beta ν X • spin i =
      shift z (mark X i - beta ν X • spin i) + beta ν X • (shift z (spin i) - spin i) := by
    rw [shift_sub,shift_smul,smul_sub]
    abel
  rw [he]
  refine (prediction_add_le hb hd R).trans ?_
  rw [prediction_smul,add_mul,add_mul,add_mul]
  refine add_le_add hu ?_
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hl.trans hr₃)
  have h₁ := rpow_le_rpow_of_exponent_ge (div_pos (Nat.cast_pos.mpr hl) hR)
    ((div_le_one hR).mpr (Nat.cast_le.mpr hr₃)) (a.small.trans (by norm_num : (1:ℝ)/8 ≤ 1))
  rw [rpow_one] at h₁
  have h₂ := (hs hl hz hr₂ i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ hD.le) (leg_pos a.free R).le)
  exact (mul_le_mul hx.bound h₂ (prediction_nonneg ..) hx.nonneg).trans_eq (by
    unfold Selection.Observation.Estimate.Single.gain
    ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
