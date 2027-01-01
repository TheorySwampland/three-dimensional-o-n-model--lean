module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One velocity grows quadratically in the radius, while
the translation has constant speed in space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Boundary

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {E B J K D₀ E₀ M n : ℝ} {L a : Point 2 → ℝ} {p : Band.Chart}

theorem special_speed (c y : Point 2) :
    ‖Carry.speed c y‖ ≤ 10*‖c‖*‖y‖^2 := by
  have h : |c ⬝ᵥ y| ≤ 3*‖c‖*‖y‖ := by
    rw [dotProduct]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have hi (i : Fin 3) (_ : i ∈ Finset.univ) :
        |c i*y i| ≤ ‖c‖*‖y‖ := by
      rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact mul_le_mul (norm_le_pi_norm c i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum hi).trans_eq ?_
    simp [mul_assoc]
  have he : ‖sqLength y‖ ≤ 4*‖y‖^2 := by
    rw [sqLength,self_dot,Real.norm_of_nonneg (mul_nonneg (by norm_num) (quadratic_nonneg _))]
    exact mul_le_mul_of_nonneg_left (quadratic_norm y) (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Carry.scale,Real.norm_eq_abs,abs_mul,abs_of_pos two_pos]
  linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg y),
    mul_le_mul_of_nonneg_right he (norm_nonneg c)]

theorem Active.coefficient (g : Active p E h x) : ‖b p.t p.s x‖ ≤ E^2 := by
  have hs := p.pos
  have hd : 1 ≤ D p.s x := le_add_of_nonneg_right (Q_nonneg hs.le _)
  have he := zero_lt_one.trans_le g.price.one
  have hb : ‖x‖ ≤ E := (p.compact g.gate).trans (by
    linarith only [g.price.room,p.one,
      le_mul_of_one_le_right p.large.le p.one])
  have hv : p.s*exp (-p.t)/(4*D p.s x) ≤ E :=
    (div_le_self (mul_pos hs (exp_pos _)).le (by linarith only [hd])).trans
      ((mul_le_of_le_one_right hs.le (exp_le_one_iff.mpr (neg_nonpos.mpr p.shift.1))).trans
        (p.curve.2.trans g.price.large))
  rw [b,norm_smul,Real.norm_of_nonneg
    (div_nonneg (mul_pos hs (exp_pos _)).le (by linarith only [hd])),sq]
  exact mul_le_mul hv hb (norm_nonneg _) he.le

theorem Active.total (g : Active p E h x) :
    (∑ i, |b p.t p.s x i|) ≤ 3*E^2 := by
  have hv (i : Fin 3) (_ : i ∈ Finset.univ) : |b p.t p.s x i| ≤ E^2 :=
    (Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm _ i).trans g.coefficient)
  simpa using Finset.sum_le_sum hv

theorem transition :
    ∃ K ≥ (1:ℝ), ∀ t ∈ Icc (0:ℝ) 1, |deriv smoothTransition t| ≤ K := by
  obtain ⟨K,hk⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).continuousOn
  exact ⟨max 1 K,le_max_left ..,fun t ht => (Real.norm_eq_abs _).ge.trans
    ((hk _ ht).trans (le_max_right ..))⟩

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
