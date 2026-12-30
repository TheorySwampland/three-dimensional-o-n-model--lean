module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Leg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform lower bound on both singular values with the actual
lattice units, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Relay

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory StatisticalMechanics
open NonGaussian (boxSum)
open NonGaussian.Threshold (axial boxSum_mono)
open scoped InnerProductSpace

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {α C K ω : ℝ}
  {R l : ℕ} {o : Site}

/-- Fixed-ratio comparison requires only the two comparisons to box density. -/
theorem eight_leg (a : Plan.Scale.Growth β ν α C T) (hR : 1 ≤ R) (hT : 8 * R ≤ T) :
    Plan.Scale.leg ν R ≤ 32 * C * Plan.Scale.leg ν (8 * R) := by
  have hC := a.constant_pos
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have h := (a.volume hR (by omega)).1.trans (mul_le_mul_of_nonneg_left
    ((Row.boxSum_mono a.free (show R ≤ 8 * R by omega)).trans (a.volume (by omega) hT).2) hC.le)
  have he := Plan.Scale.leg_pos a.free (8 * R)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Plan.Scale.leg_sq a.free, mul_pow, Plan.Scale.leg_sq a.free]
  refine le_of_mul_le_mul_left (h.trans ?_) (by positivity)
  push_cast
  have ha := Row.axial_nonneg a.free (8 * R)
  nlinarith only [show 0 ≤ C ^ 2 * (R : ℝ) ^ 3 * NonGaussian.Threshold.axial ν (8 * R) by positivity]

theorem trial_square (a : Plan.Scale.Growth β ν α C T) (hl : 1 ≤ l) (hT : l ≤ T)
    (hp : PairBound μ ν (offset o l)) (ω : ℝ) :
    (∫ σ, ‖reading (offset o l) (ω / Plan.Scale.leg ν l) σ‖ ^ 2 ∂μ.toMeasure) ≤
      4096 * C * ω ^ 2 := by
  have hC := a.constant_pos
  have hL := Plan.Scale.leg_pos a.free l
  have hn : (0 : ℝ) < (offset o l).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (offset_nonempty _ _))
  refine ((PairBound.square hp) a.free (fun _ hx _ hy => offset_sub hx hy) _).trans ?_
  rw [div_le_iff₀ hn]
  refine (mul_le_mul_of_nonneg_left (a.volume hl hT).2 (sq_nonneg _)).trans ?_
  rw [← Plan.Scale.leg_sq a.free]
  calc
    _ = C * ω ^ 2 * (l : ℝ) ^ 3 := by field_simp
    _ ≤ C * ω ^ 2 * (4096 * ((offset o l).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (offset_card_real o l) (by positivity)
    _ = _ := by ring

/-- A lower singular value at the actual pair of radii. The coefficient
uses the doubled convention of `wire`. -/
theorem coefficient_lower (a : Plan.Scale.Growth β ν α C T) (hl : 1 ≤ l) (hR : l ≤ R)
    (hT : 8 * R ≤ T) (hp : PairBound μ ν (offset o l)) (hm : ResamplesWindow β (move o (box l)) μ)
    (hK : 0 ≤ K) (hw : ∀ x, |wire β μ (move o (box R)) (move o (box l)) x 0| ≤
      K * Plan.Scale.leg ν R / Plan.Scale.leg ν l) (hω : 0 < ω) (hs : 2097152 * K * C ^ 2 * ω ≤ 1) :
    (128 * C)⁻¹ * ω * Plan.Scale.leg ν R / Plan.Scale.leg ν l ≤
      coefficient β (move o (box R)) (offset o l) (ω / Plan.Scale.leg ν l) := by
  have hc := a.constant_pos
  have hL := Plan.Scale.leg_pos a.free l
  have hD := Plan.Scale.leg_pos a.free R
  have hA : move o (box l) ⊆ move o (box R) :=
    Prediction.move_inside (by rw [Prediction.gap_self, zero_add]; exact hR)
  have hM := aligned_lower a.free o (hl.trans hR) ((offset_subset o l).trans hA)
    (offset_nonempty _ _) (div_pos hω hL).le
  change ω / Plan.Scale.leg ν l * (Plan.Scale.leg ν (8 * R) / 2) ≤ _ at hM
  have hm' : 2 * ((128 * C)⁻¹ * ω * Plan.Scale.leg ν R / Plan.Scale.leg ν l) ≤
      alignedMean β (move o (box R)) (reading (offset o l) (ω / Plan.Scale.leg ν l)) := by
    refine le_trans ?_ hM
    calc
      _ = ω / Plan.Scale.leg ν l * (Plan.Scale.leg ν R / (32 * C) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact eight_leg a (hl.trans hR) hT))
        (by norm_num)) (by positivity)
  have he := coefficient_error hm hA (offset_subset o l) (ω / Plan.Scale.leg ν l) hw
  have he' := he.trans (mul_le_mul_of_nonneg_left (trial_square a hl (by omega) hp ω) (by positivity))
  have hb : 4 * (K * Plan.Scale.leg ν R / Plan.Scale.leg ν l) * (4096 * C * ω ^ 2) ≤
      (128 * C)⁻¹ * ω * Plan.Scale.leg ν R / Plan.Scale.leg ν l := by
    calc
      _ = (128 * C)⁻¹ * ω * Plan.Scale.leg ν R / Plan.Scale.leg ν l * (2097152 * K * C ^ 2 * ω) := by
        field_simp
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs
  linarith only [hm', (abs_le.mp (he'.trans hb)).1]

end

section

variable {β : ℝ} {T : ℕ}

open Filter
open NonGaussian.Threshold (axial)
open Plan.Scale

variable {ν : State} {α C K N h x : ℝ} {r : ℕ}

theorem trial_ratio (t : Plan.Scale.Level β ν α C N h r x) :
    leg ν (wallRadius r N α h x) / leg ν (trialRadius r N α h x) ≤
      N ^ (-sigma α h / 4) := by
  have hy := t.start.trans t.order.1.le
  have hb := (t.increment hy t.order.2.1.le t.wall_le_one).magnetic
  have he : Q ν r N (x + sigma α h) - Q ν r N (x + h - sigma α h) ≤
      (-sigma α h / 4) * (2 : ℝ) := by
    linarith only [hb, t.reserve, t.narrow,
      mul_nonneg t.growth.pos.le (sub_nonneg.mpr t.order.2.1.le)]
  apply le_of_sq_le_sq _ (Real.rpow_nonneg t.pos.le _)
  rw [div_pow, Plan.Scale.leg_sq t.growth.free, Plan.Scale.leg_sq t.growth.free, wallRadius, trialRadius,
    ← Plan.Scale.Q_power t.growth.free t.large, ← Real.rpow_mul_natCast t.pos.le, Nat.cast_two]
  exact Real.rpow_le_rpow_of_exponent_le t.large.le he

theorem TrialThreshold.cutoff (u : TrialThreshold α C K N h)
    (t : Plan.Scale.Level β ν α C N h r x) (hK : 1 ≤ K) :
    2097152 * K * C ^ 2 * omega α h N ≤ 1 := by
  have ht := u.trial
  rw [div_inv_eq_mul] at ht
  rw [omega, neg_div, Real.rpow_neg t.pos.le, ← div_eq_mul_inv, div_le_one
    (Real.rpow_pos_of_pos t.pos _)]
  apply le_trans _ ht
  have hp := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ K * C ^ 2)
  linarith only [hp, show 0 ≤ K ^ 2 * C ^ 2 by positivity]

theorem TrialThreshold.bound (u : TrialThreshold α C K N h)
    (t : Plan.Scale.Level β ν α C N h r x) (hK : 1 ≤ K) :
    K * leg ν (wallRadius r N α h x) / leg ν (trialRadius r N α h x) ≤ (1 : ℝ) / 4 := by
  rw [mul_div_assoc]
  have hk := zero_le_one.trans hK
  refine (mul_le_mul_of_nonneg_left (trial_ratio t) hk).trans ?_
  have hw := (TrialThreshold.cutoff u) t hK
  have hf := mul_le_mul_of_nonneg_left (one_le_pow₀ t.growth.constant (n := 2))
    (show 0 ≤ K * omega α h N from mul_nonneg hk (omega_pos t.pos α h).le)
  change K * omega α h N ≤ _
  linarith only [hw, hf]

end

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory StatisticalMechanics LayerBridge.Surface

open Plan.Scale
open Substitute (Prior divergence bitCost)

variable {ν μ : State} {o : Site} {α C K N h x : ℝ} {r s l d : ℕ}

variable (β) in
/-- Pointwise bound from the one-leg wired estimate. The two inputs
are the original lattice radii, so the outer normalization cancels. -/
def Wired (ν μ : State) (o : Site) (s d : ℕ) (K : ℝ) : Prop :=
  ∀ y i, |wire β μ (move o (box d)) (move o (box s)) y i| ≤ K * leg ν d / leg ν s

theorem Wired.ratio (t : Plan.Scale.Level β ν α C N h r x) (u : TrialThreshold α C K N h)
    (hk : 1 ≤ K) (hμ : Reference β ν μ (move o (box (wallRadius r N α h x))))
    (hw : Wired β ν μ o (trialRadius r N α h x) (wallRadius r N α h x) K) :
    let b := K * leg ν (wallRadius r N α h x) / leg ν (Plan.Scale.radius r N x)
    let c := coefficient β (move o (box (wallRadius r N α h x)))
      (offset o (trialRadius r N α h x)) (trialWeight ν r N α h x)
    0 < c ∧ (b / c) ^ 2 ≤ (K / (128 * C)⁻¹) ^ 2 * N ^ (-sigma α h / 4) := by
  intro b c
  have hl : 1 ≤ trialRadius r N α h x :=
    radius_pos t.inner t.large.le (t.start.trans t.order.1.le)
  have hd : trialRadius r N α h x ≤ wallRadius r N α h x := t.radii.2.1.le
  have hs := cube_inside o hd
  have hK := zero_lt_one.trans_le hk
  have hm := coefficient_lower t.growth hl hd t.outer (hμ.pair _ ((offset_subset o _).trans hs))
    (hμ.inside _ hs).window hK.le (fun y => hw y 0)
    (omega_pos t.pos α h) ((TrialThreshold.cutoff u) t hk)
  have hC := t.growth.constant_pos
  have hω := omega_pos t.pos α h
  have hw' := Plan.Scale.leg_pos t.growth.free (wallRadius r N α h x)
  have hl' := Plan.Scale.leg_pos t.growth.free (trialRadius r N α h x)
  have hs' := Plan.Scale.leg_pos t.growth.free (Plan.Scale.radius r N x)
  exact ⟨lt_of_lt_of_le (by positivity) hm, t.coefficient hK (by positivity)
    (by unfold b; positivity) le_rfl hm⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay
end
