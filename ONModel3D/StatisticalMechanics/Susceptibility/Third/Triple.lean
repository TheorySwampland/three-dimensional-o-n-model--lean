module

public import ONModel3D.StatisticalMechanics.Susceptibility.Third.Rotation
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Express the three-leg cumulant as the real-field variation plus its
charge correction. The causal discriminant bounds the resulting term
by three square roots of same-sign deficits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third

open LeeYang
open LayerBridge.Capacity (mean_sub)
open ExternalField.Decay (continuous_coord)
open Probe (charge charge_pair leg leg_causal leg_value moment continuous_action
  cubic cubic_sq admits defect_nonneg)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

theorem pair_value (f : V → ℝ) (z x : V) :
    moment (A.action f) A.j [leg A.i A.j z, leg A.i A.j x] =
      mean (A.action f) (fun σ => (σ x).val A.i * (σ z).val A.i) - A.T f x z := by
  rw [moment_pair, P, Probe.charge_perm _ _ (List.Perm.swap _ _ []), charge_pair]
  exact mean_sub _ ((continuous_coord x A.i).mul (continuous_coord z A.i))
    ((continuous_coord x A.j).mul (continuous_coord z A.j)) (continuous_action A f)

theorem moment_three (f : V → ℝ) (z x y : V) :
    moment (A.action f) A.j [leg A.i A.j z, leg A.i A.j x, leg A.i A.j y] =
      -(mean (A.action f) (fun σ => P A x y σ * (σ z).val A.i) -
        mean (A.action f) (fun σ => Q A x y σ * (σ z).val A.j)) := by
  have h := Probe.moment_leg A.ij (A.action f) [z,x,y]
  norm_num at h
  rw [h, ← mean_sub _ (F := fun σ => P A x y σ * (σ z).val A.i)
    (G := fun σ => Q A x y σ * (σ z).val A.j)
    ((continuous_P A x y).mul (continuous_coord z A.i))
    ((continuous_Q A x y).mul (continuous_coord z A.j)) (continuous_action A f)]
  refine congrArg Neg.neg (congrArg _ (funext fun σ => ?_))
  rw [P, charge_pair]
  simp [charge, Q, Complex.mul_re, Complex.mul_im]
  ring

def term (f : V → ℝ) (x y z : V) :=
  cubic (A.action f) A.j (leg A.i A.j x) (leg A.i A.j y) (leg A.i A.j z)

theorem term_eq (f : V → ℝ) (x y z : V) :
    term A f x y z = axial A f x y z + correction A f x y z := by
  rw [term, cubic, moment_three, leg_value, leg_value, leg_value, pair_value, pair_value, moment_pair]
  unfold axial correction covariance Frame.m
  ring

theorem term_le (f : V → ℝ) (x y z : V) :
    |term A f x y z| ≤ 2 * Real.sqrt (A.defect f x y) *
      (Real.sqrt (A.defect f x z) * Real.sqrt (A.defect f z y)) := by
  have : Nonempty V := ⟨x⟩
  have h := cubic_sq (admits A f) (leg_causal A.ij x) (leg_causal A.ij y) (leg_causal A.ij z)
  rw [curve_eq, curve_eq, curve_eq, defect_comm A f z x] at h
  apply abs_le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt (defect_nonneg A _ _ _)]
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third
end
