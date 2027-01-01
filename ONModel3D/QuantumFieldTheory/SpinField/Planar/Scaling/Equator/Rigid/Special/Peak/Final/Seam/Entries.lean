module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Subtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Convert a tensor price at the common wall and add the scalar primitive difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

theorem tensor_bound (hu : 0 < u) (hm : 128 ≤ u*exp t)
    (h : WallFilter.Linear.Entries (Count.inner (exp t) u) U K) (i j : Fin 3) :
    u^3 * prediction (Selection.Observation.Estimate.Discrete.tensor (spacing t) U i j) (Count.inner (exp t) u) ≤ 128^3*K := by
  have he := (Count.inner_bounds hm).2.2
  have hj := pow_le_pow_left₀ (by positivity) he 3
  have hi := mul_le_mul_of_nonneg_right hj
    (prediction_nonneg (fun σ => U σ i j) (Count.inner (exp t) u))
  rw [Selection.Observation.Estimate.Discrete.tensor,prediction_smul,abs_of_pos (by simp only [spacing]; positivity : 0 < (spacing t).val⁻¹ ^ 3)]
  simp only [spacing,exp_neg,inv_inv]
  rw [← mul_assoc,← mul_pow]
  refine hi.trans ?_
  rw [mul_pow (128:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.price i j) (by norm_num)

theorem entries (hu : 0 < u) (hm : 128 ≤ u*exp t)
    (h : WallFilter.Linear.Entries (Count.inner (exp t) u) U K)
    (hU : ∀ i j, IsScalarProbe (fun σ => U σ i j))
    (hX : IsScalarProbe X) (h₀ : DependsOn X (box (Count.inner (exp t) u) : Set Site))
    (hx : u^3 * prediction X (Count.inner (exp t) u) ≤ M) :
    Entries (exp t) u (128^3*K+M) (Count.corrected (spacing t) U X) := by
  have ht (i j) : IsScalarProbe (Selection.Observation.Estimate.Discrete.tensor (spacing t) U i j) := (hU i j).smul _
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold Count.corrected
    split
    · exact (ht i j).add (hX.smul _)
    exact (ht i j).add .zero
  · intro i j σ τ he
    have hv : Selection.Observation.Estimate.Discrete.tensor (spacing t) U i j σ = Selection.Observation.Estimate.Discrete.tensor (spacing t) U i j τ :=
      congrArg ((spacing t).val⁻¹^3 • ·) (h.support i j he)
    simp only [Count.corrected,Pi.add_apply,hv]
    split
    · rw [Pi.smul_apply,Pi.smul_apply,h₀ he]
    rfl
  intro i j
  have hp := tensor_bound hu hm h i j
  have hn := prediction_nonneg X (Count.inner (exp t) u)
  rw [Count.corrected]
  by_cases he : i = j
  · rw [ite_eq_left he]
    refine (mul_le_mul_of_nonneg_left (prediction_add_le (ht i j).bounded
      (hX.bounded.smul (1/3:ℝ)) _) (pow_nonneg hu.le 3)).trans ?_
    rw [prediction_smul,mul_add]
    exact add_le_add hp ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hn (by norm_num : |(1/3:ℝ)| ≤ 1)) (pow_nonneg hu.le 3)).trans hx)
  rw [ite_eq_right he,add_zero]
  exact hp.trans (le_add_of_nonneg_right ((mul_nonneg (pow_nonneg hu.le 3) hn).trans hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
