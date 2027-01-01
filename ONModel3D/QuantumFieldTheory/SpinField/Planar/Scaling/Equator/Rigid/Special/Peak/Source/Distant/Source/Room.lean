module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Threshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Above the threshold all lengths, calibration costs, and guard
requirements can be paid on the same mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

namespace Room

variable (h : Room G K D N T P k δ)
include h

theorem positive : 0 < k := one_pos.trans_le h.magnitude

theorem small_le : k^δ ≤ k := by
  exact (rpow_le_rpow_of_exponent_le h.magnitude (by linarith only [h.small.2] : δ ≤ 1)).trans_eq
    (rpow_one _)

theorem large : 10^10 ≤ k := by
  obtain ⟨Z,hZ,he⟩ := h.costs
  exact hZ.initial.trans ((le_mul_of_one_le_right (zero_le_one.trans hZ.one)
    (one_le_pow₀ h.unit)).trans (he.trans h.small_le))

theorem budget : D ≤ k^(δ/2) := by
  obtain ⟨Z,hZ,he⟩ := h.costs
  have hv := hZ.correction.trans ((le_mul_of_one_le_right (zero_le_one.trans hZ.one)
    (one_le_pow₀ h.unit)).trans he)
  refine le_of_sq_le_sq ?_ (rpow_nonneg h.positive.le _)
  rwa [← rpow_mul_natCast h.positive.le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]

theorem threshold_le (v : ℝ) (hv : ∀ Z, Threshold Z K D N T G → v ≤ Z) : v ≤ k^δ := by
  obtain ⟨Z,hZ,he⟩ := h.costs
  exact (hv Z hZ).trans ((le_mul_of_one_le_right (zero_le_one.trans hZ.one)
    (one_le_pow₀ h.unit)).trans he)

theorem size {j : ℕ} (hj : j ≤ 8) : 4*P^j ≤ k^δ := by
  obtain ⟨Z,hZ,he⟩ := h.costs
  exact (mul_le_mul hZ.base (pow_le_pow_right₀ h.unit hj) (pow_nonneg
    (zero_le_one.trans h.unit) _) (zero_le_one.trans hZ.one)).trans he

theorem shift (hc : depth c ≤ P) : 4*depth c ≤ k^δ := by
  have hv := h.size (by decide : 1 ≤ 8)
  rw [pow_one] at hv
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)).trans hv

theorem expense_le (hl : 1 ≤ L) (hL : L ≤ P) (_hk : 1 ≤ K) : expense K L ≤ k^δ := by
  obtain ⟨Z,hZ,he⟩ := h.costs
  have h₁ := one_pos.trans_le hl
  have hu : expense K L ≤ expense K 1*L^6 := by
    have hv : 1 ≤ L^6 := one_le_pow₀ hl
    unfold expense
    linarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ (4:ℝ)^(17/4:ℝ) by positivity)]
  exact hu.trans ((mul_le_mul hZ.regular
    ((pow_le_pow_left₀ h₁.le hL _).trans (pow_le_pow_right₀ h.unit (by decide : 6 ≤ 8)))
    (by positivity) (zero_le_one.trans hZ.one)).trans he)

theorem mark (hc : depth c ≤ P) (hl : 1 ≤ L) (hL : L ≤ P) (hk : 1 ≤ K)
    (hz : ‖F.position z‖ = k) (hw : k ≤ 4*w.L) : Mark F w z c k D K L δ :=
  ⟨h.large,(h.threshold_le _ (fun _ h => h.high)).trans h.small_le,
    hz,hw,h.shift hc,h.expense_le hl hL hk,h.budget⟩

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
