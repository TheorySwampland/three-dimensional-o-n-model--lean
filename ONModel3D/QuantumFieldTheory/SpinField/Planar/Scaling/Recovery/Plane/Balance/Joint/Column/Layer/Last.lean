module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Legs
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! The final column layer separates the horizontal face from the two
time ends with contractive time operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer

open Matrix Finset Heat
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Matrix.Norms.L2Operator

theorem last : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m b,
    Separate (layer n m b) contract
      (C^(2*b.val) * (Real.exp (betaChi*(b.val : ℝ)) * ‖Flat.layer n m b‖)) := by
  classical
  obtain ⟨C,hC,hlegs⟩ := Column.legs
  refine ⟨C,hC,fun n m b => ?_⟩
  obtain ⟨L,inst,a,u,v,ha,hcost,hu,hv,he⟩ := hlegs n (Fin 2 × ZMod b.val)
  let _ : Fintype L := inst
  let A (l : L) := modified n m b (fun x => u l (x ∘ bind m b))
  let N : ℝ := Real.exp (betaChi * (b.val : ℝ)) * ‖Flat.layer n m b‖
  have hN : 0 ≤ N := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hA (l : L) : ‖A l‖ ≤ N := modified_norm n m b _ (fun x => hu l (x ∘ bind m b))
  have hentry (x k : Face n b) :
      Board.Layer.legs n x k = ∑ l, a l * (u l x * v l k) := by
    simpa only [Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
      using congrArg (fun M : Matrix (Face n b) (Face n b) ℝ => M x k) he
  have hexpand (k : Face n b) : layer n m b k = ∑ l, (a l * v l k) • A l := by
    ext i j
    simp only [layer,Board.Layer.layer,A,modified,Board.Space.chain,Matrix.of_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hentry,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun x _ => by ring
  refine ⟨L,inst,fun l => a l * ‖A l‖,v,fun l => ‖A l‖⁻¹ • A l,
    fun l => mul_nonneg (ha l) (norm_nonneg _),?_,?_,?_,?_⟩
  · calc
      _ ≤ ∑ l, a l * N := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hA l) (ha l)
      _ = (∑ l, a l) * N := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        simpa only [Fintype.card_prod,Fintype.card_fin,ZMod.card] using hcost) hN
  · intro l
    exact (congrArg (fun F : Fintype (Face n b) => ∑ k ∈ @Finset.univ _ F, (v l k)^2)
      (Subsingleton.elim _ _)).le.trans (hv l)
  · intro l
    rw [contract,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (A l)))]
    by_cases hz : ‖A l‖ = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz]
  · intro k
    rw [hexpand]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    by_cases hz : ‖A l‖ = 0
    · rw [norm_eq_zero.mp hz]
      simp
    · rw [mul_right_comm (a l) ‖A l‖,mul_assoc,mul_inv_cancel₀ hz,mul_one]

theorem last_exp : ∃ K : ℝ, 0 ≤ K ∧ ∀ n m b,
    Separate (layer n m b) contract (Real.exp (K*(b.val : ℝ)) * ‖Flat.layer n m b‖) := by
  obtain ⟨C,hC,hlast⟩ := last
  refine ⟨2 * Real.log C + betaChi,add_nonneg
    (mul_nonneg zero_le_two (Real.log_nonneg hC)) NonGaussian.Threshold.betaChi_pos.le,?_⟩
  intro n m b
  have hp : C^(2*b.val) = Real.exp (((2*b.val : ℕ) : ℝ) * Real.log C) := by
    rw [Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans_le hC)]
  have he : (((2*b.val : ℕ) : ℝ) * Real.log C + betaChi * (b.val : ℝ)) =
      (2 * Real.log C + betaChi) * (b.val : ℝ) := by
    push_cast
    ring
  simpa only [hp,← mul_assoc,← Real.exp_add,he] using hlast n m b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer
end
