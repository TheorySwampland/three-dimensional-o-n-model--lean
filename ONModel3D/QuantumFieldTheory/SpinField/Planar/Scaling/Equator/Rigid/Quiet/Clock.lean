module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Template
import Mathlib.Tactic.Linarith

/-! Real logarithmic times use a stepwise constant lattice tensor.
Passing to the preceding integer radius changes only the fourth power
of the spatial unit. The physical wall and the raw table are identical. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Collision Filter NonGaussian Stress.Fixed
open Peak.Wall (terminal)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Selection.Observation.Estimate.Discrete.Change (smooth_cubic)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open scoped Topology

variable {ν : State} {k : ℕ} {t : ℝ}

theorem preceding (ht : 0 ≤ t) :
    ∃ j : ℕ, terminal t = j+1 ∧ |stamp j-t| ≤ 1 ∧ Real.exp (t-stamp j) ≤ 2 := by
  have hn : 1 ≤ terminal t := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr ht)
  let j := terminal t - 1
  have hj : terminal t = j+1 := (Nat.sub_add_cancel hn).symm
  have he : Real.exp (stamp j) = (terminal t:ℝ) := by
    rw [hj,stamp,Real.exp_neg,Real.exp_log (Trace.mesh j).property]
    simp only [Trace.mesh,reciprocal,inv_inv]
  have h₁ : stamp j ≤ t := Real.exp_le_exp.mp (he.trans_le (Nat.floor_le (Real.exp_pos t).le))
  have h₂ : Real.exp (t-stamp j) ≤ 2 := by
    rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _),he]
    have hx : Real.exp t < (terminal t:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hx, show (1:ℝ) ≤ terminal t by exact_mod_cast hn]
  have h₃ : t-stamp j ≤ 1 :=
    Real.exp_le_exp.mp (h₂.trans (by linarith only [Real.add_one_le_exp 1]))
  exact ⟨j,hj,by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)]; exact h₃,h₂⟩

private theorem rescale (U : Raw) (i : Fin 3) (s t : ℝ) :
    vector (spacing t) U i = Real.exp (t-s)^4 • vector (spacing s) U i := by
  rw [vector,vector,smul_smul]
  simp only [spacing,Real.exp_neg,inv_inv,Real.exp_sub,div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 4 (Real.exp_pos s).ne')]

theorem integer_wall (ν : State) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ) (ht : 0 ≤ t) :
    let V := trajectory ν k hk D α κ A
    ∃ j : ℕ, |stamp j-t| ≤ 1 ∧ ∀ i, prediction (vector (spacing t) (V t) i) (terminal t) ≤
      16 * prediction (component V j) (j+1) := by
  intro V
  obtain ⟨j,hj,hw,hr⟩ := preceding ht
  have he : V t = V (stamp j) := by
    unfold V trajectory
    rw [stamp_terminal,hj]
  have hc : CubicTensor (V (stamp j)) :=
    smooth_cubic (Construction.Mesh.Grid.tensor_cubic _) _
  have hm : spacing (stamp j) = Trace.mesh j := Selection.Speed.spacing_neg_log _
  refine ⟨j,hw,fun i => ?_⟩
  rw [he,hj,rescale _ _ (stamp j),hm,prediction_smul,
    abs_of_pos (pow_pos (Real.exp_pos _) _),equal_components hc _ _ i 1]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Real.exp_pos _).le hr 4).trans_eq (by norm_num)) (prediction_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
