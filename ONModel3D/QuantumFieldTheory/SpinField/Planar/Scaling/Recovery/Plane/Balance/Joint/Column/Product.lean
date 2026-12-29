module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Definition
import Mathlib.Tactic.Ring

/-! Concatenating two expansions multiplies their costs and keeps the side vectors in the unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker


variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    {A : X → Matrix I I ℝ} {B : Y → Matrix I I ℝ}
    {P Q R : Matrix I I ℝ → Prop} {a b : ℝ}

omit [DecidableEq I] in
theorem Separate.product (ha : Separate A P a) (hb : Separate B Q b)
    (hm : ∀ M N, P M → Q N → R (M*N)) :
    Separate (fun xy : X × Y => A xy.1 * B xy.2) R (a*b) := by
  have ha₀ := ha.nonneg
  obtain ⟨L,f,c,u,M,hc,he,hu,hM,hA⟩ := ha
  obtain ⟨K,g,d,v,N,hd,hf,hv,hN,hB⟩ := hb
  refine ⟨L × K,inferInstance,fun p => c p.1 * d p.2,
    fun p xy => u p.1 xy.1 * v p.2 xy.2,fun p => M p.1 * N p.2,
    fun p => mul_nonneg (hc _) (hd _),?_,?_,fun p => hm _ _ (hM p.1) (hN p.2),?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul he hf (Finset.sum_nonneg fun i _ => hd i) ha₀
  · intro p
    rw [Fintype.sum_prod_type]
    simp only [mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hu p.1)).trans
      (hv p.2)
  · intro xy
    dsimp only
    rw [hA,hB,Matrix.sum_mul,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    ring

theorem square_mass {M N : Matrix I I ℝ} (hM : square M) (hN : square N) :
    traceUnit (M*N) := by
  have h : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM,map_one]
    exact ContinuousLinearMap.norm_id_le
  simpa only [traceUnit,Matrix.mul_one] using mass_mul_mul_le_one hM hN h

theorem square_contract {M N : Matrix I I ℝ} (hM : square M) (hN : contract N) :
    square (M*N) :=
  trace_mul_le_one hM hN

theorem square_norm {M : Matrix I I ℝ} (hM : square M) : contract M :=
  norm_le_one_of_trace hM

theorem contract_mul {M N : Matrix I I ℝ} (hM : contract M) (hN : contract N) :
    contract (M*N) :=
  (norm_mul_le M N).trans ((mul_le_of_le_one_right (norm_nonneg M) hN).trans hM)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
