module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Expression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the one disk of a record, the modified leg uses at most two inverse square roots. All other legs cost the same fixed amount as in a subword. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries Reference
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X]
    (T : Panel A) (q : Law (↥T.sites → A))
    (g : T.Test → X → Direction) (x : X) (h : T.Test →ₗ[ℝ] Direction)
    {Z B M H D E η : ℝ} {k r j d : ℕ}
open Unchanged (Bounded)
variable (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : T.legs.card ≤ j) {o : T.Ω}
    (hc : Bounded T g x k B H o)
local notation "N" => testNorm k H⁻¹
local notation "Z₀" => 4*M^2*B^(j+1)

theorem mul {a b : Direction} (ha : testNorm k H a ≤ B) (hb : testNorm k H b ≤ M) :
    testNorm k H (a*b) ≤ B*M :=
  (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) ((apply_nonneg ..).trans ha))

theorem upper (hB : 1 ≤ B) (hM : 1 ≤ M) (j : ℕ) :
    B^j ≤ 4*M^2*B^(j+1) := by
  have h₁ : 1 ≤ 4*M^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)
  exact (pow_le_pow_right₀ hB (Nat.le_succ j)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hB) _) h₁)

include hB hL hc in
omit [Fintype A] in
theorem rest_le (i : T.I) : N (rest T g x i o) ≤ B^j :=
  (Bounded.product T g x hc _ (erase_subset i T.legs)).trans
    (pow_le_pow_right₀ hB ((card_le_card (erase_subset i T.legs)).trans hL))

include hB hL hM hc

omit [Fintype A] in
theorem full_le : N (full T g x o) ≤ Z₀ :=
  (Bounded.product T g x hc T.legs (Subset.refl _)).trans
    ((pow_le_pow_right₀ hB hL).trans (upper hB hM j))

theorem point_le (i : T.I) (hi : i ∈ T.legs) (hi' : (√(q.mean (T.pair i)))⁻¹ ≤ M) :
    N (point T q g x i o) ≤ Z₀ := by
  have h₀ := zero_le_one.trans hB
  have hp : N (C (√(q.mean (T.pair i)))⁻¹) ≤ M := by
    rw [testNorm,radius_C,realNorm_eq,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hi'
  refine (mul (mul hc.joint (mul (hc.mixed i hi) hp)) (rest_le T g x hB hL hc i)).trans ?_
  rw [pow_succ B j]
  have hh := mul_le_mul (le_self_pow₀ hM two_ne_zero)
    (le_mul_of_one_le_right (pow_nonneg h₀ j) hB) (pow_nonneg h₀ j) (sq_nonneg M)
  linarith only [hh]

omit [Fintype A] in
theorem edge_le (i : T.I) (hi : i ∈ T.legs) : N (edge T g x i o) ≤ Z₀ := by
  refine (mul (mul hc.joint (mul (hc.leg i hi) (hc.margin i hi)))
    (rest_le T g x hB hL hc i)).trans ?_
  rw [pow_succ B j]
  have hn := mul_le_mul_of_nonneg_right (one_le_pow₀ hM (n := 2))
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) j) (zero_le_one.trans hB))
  linarith only [hn]

omit hM in
theorem pair_le (i : T.I) (hi : i ∈ T.legs) (hq : 0 < q.mean (T.pair i))
    (hi' : (√(q.mean (T.pair i)))⁻¹ ≤ M) :
    N (pair T q g x i o) ≤ Z₀ := by
  have hp : N (C (q.mean (T.pair i))⁻¹) ≤ M^2 := by
    rw [testNorm,radius_C,realNorm_eq,abs_of_pos (inv_pos.mpr hq)]
    have hh := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hi' 2
    rwa [inv_pow,Real.sq_sqrt hq.le] at hh
  have hh : N (C (1/2:ℝ)) ≤ 1 := by rw [testNorm,radius_C,realNorm_eq]; norm_num
  refine (mul (mul hc.joint (mul (hc.leg i hi) (mul hh (mul (hc.pair i hi) hp))))
    (rest_le T g x hB hL hc i)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
