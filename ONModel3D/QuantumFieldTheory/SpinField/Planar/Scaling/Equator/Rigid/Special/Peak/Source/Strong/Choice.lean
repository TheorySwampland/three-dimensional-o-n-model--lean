module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the intermediate hole and interpolation degree once the separation threshold and desired error have been specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open Expansion (Schedule Series Line adjusted weighted response affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}

def slack (A : Schedule ν ceiling) (D b v : ℝ) :=
  (D^2+1)*((A.error+1)*b^(-(10:ℝ))*v^(A.σ/2))

variable (A : Schedule ν ceiling)

theorem error_pos : 0 < A.error + 1 := by
  have h₁ := A.fee_nonneg
  have h₂ := A.full_nonneg
  have h₃ := A.separate
  unfold Schedule.error
  positivity

theorem tiny (D : ℝ) (p q : ℕ) :
    ∃ m : ℕ, q ≤ m ∧ ∀ᶠ R : ℝ in atTop,
      slack A D ((R^q)⁻¹) ((R^m)⁻¹) ∈ Icc (0:ℝ) ((R^p)⁻¹) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (((1+q*10+p:ℕ):ℝ)/(A.σ/2))
  let m := j+q
  have hs : (((1+q*10+p:ℕ):ℝ)) ≤ (m:ℝ)*(A.σ/2) :=
    ((div_lt_iff₀ (half_pos A.exponent.1)).mp hj).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..))
        (half_pos A.exponent.1).le)
  let Z := (D^2+1)*(A.error+1)
  have he := error_pos A
  refine ⟨m,Nat.le_add_left ..,?_⟩
  filter_upwards [eventually_ge_atTop Z,eventually_ge_atTop (1:ℝ)] with R hr hR
  have h₀ := zero_lt_one.trans_le hR
  unfold slack
  refine ⟨by positivity,?_⟩
  rw [rpow_neg (by positivity : 0 ≤ (R^q)⁻¹),rpow_ofNat,inv_pow,inv_inv,
    inv_rpow (pow_nonneg h₀.le m),← rpow_natCast_mul h₀.le]
  have hw := rpow_le_rpow_of_exponent_le hR hs
  rw [rpow_natCast,pow_add,pow_add,pow_one,pow_mul] at hw
  have hv : Z*(R^q)^10*R^p ≤ R^((m:ℝ)*(A.σ/2)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (R^q)^10))
      (by positivity : 0 ≤ R^p)).trans hw
  rw [← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  unfold Z at hv
  linarith only [hv]

theorem cost_degree (B : ℝ) (m q : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ᶠ R : ℝ in atTop,
      ∀ V : ℝ, |V| ≤ B * R^q →
      A.ceiling |V| * ((R^m)⁻¹)^(-(14:ℝ)) * (R⁻¹)^n ≤ 1 := by
  let n := q + m*14 + 2
  have hk : 0 ≤ 8*A.high^2*A.M^2 := by positivity
  refine ⟨n,by omega,?_⟩
  filter_upwards [eventually_ge_atTop (A.ceiling B),eventually_ge_atTop (1:ℝ)] with R hr hR
  intro V hV
  have h₀ := zero_lt_one.trans_le hR
  have he : A.ceiling |V| ≤ R * R^q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (pow_nonneg h₀.le q))
    unfold Schedule.ceiling
    rw [add_mul _ _ (R^q),mul_right_comm B]
    apply add_le_add (le_mul_of_one_le_right hk (one_le_pow₀ hR))
    exact mul_le_mul_of_nonneg_right hV (by rw [← sq]; positivity)
  rw [rpow_neg (by positivity : 0 ≤ (R^m)⁻¹),rpow_ofNat,inv_pow,inv_inv,inv_pow,
    ← div_eq_mul_inv,div_le_iff₀ (pow_pos h₀ n),one_mul]
  unfold n
  rw [pow_add,pow_add,pow_mul]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (R^m)^14)).trans ?_
  exact le_trans (le_of_eq (by ring : R * R^q * (R^m)^14 = R^q * (R^m)^14 * R))
    (mul_le_mul_of_nonneg_left (by nlinarith only [hR] : R ≤ R^2) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
