module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Trace
import Mathlib.Tactic.Positivity

/-! Removing the constant term of the multiplication series gives the perturbation bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

open UniqueCFT.Modular

namespace TraceAction

theorem determined {Ω : H} (hc : Cyclic M.commutant Ω) {A B : H →L[ℂ] H}
    (hA : A ∈ M) (hB : B ∈ M) (he : A Ω = B Ω) : A = B := by
  refine ContinuousLinearMap.ext fun z =>
    congrFun (hc.equalizer A.continuous B.continuous (funext fun Y => ?_)) z
  change A (Y.val Ω) = B (Y.val Ω)
  have hY {T : H →L[ℂ] H} (hT : T ∈ M) : T (Y.val Ω) = Y.val (T Ω) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp Y.property T hT) Ω
  rw [hY hA,hY hB,he]

private theorem series_tail {T : H →L[ℂ] H} (ht : ‖T‖ ≤ c) :
    ‖NormedSpace.exp T - 1‖ ≤ exp c - 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)
  have h' := (hasSum_nat_add_iff' 1).mpr (Multiplier.real_series c)
  rw [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul] at h
  rw [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_mul] at h'
  refine h.norm_le_of_bounded h' fun n => ?_
  rw [norm_smul,Multiplier.exp_coeff]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le' T (Nat.succ_pos n)).trans
    (pow_le_pow_left₀ (norm_nonneg T) ht _)) (by positivity)

theorem change {Ω : H} (hc : Cyclic M.commutant Ω) (hj : j (vacuum Q) = Ω)
    (h : TraceAction M j c X) (ha : 0 ≤ a) :
    ‖(h.exponential ha).op - 1‖ ≤ exp (a*c) - 1 := by
  have k : TraceAction M j (a*c) (fun w => a*X w) := by
    simpa only [abs_of_nonneg ha] using h.smul a
  have he : (h.exponential ha).op = NormedSpace.exp k.op := by
    have hclosed : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
      rw [VonNeumannAlgebra.coe_toStarSubalgebra,← M.centralizer_centralizer]
      exact Set.isClosed_centralizer _
    have hm : NormedSpace.exp k.op ∈ M :=
      hclosed.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) k.op)
        (.of_forall fun s => sum_mem fun n _ => SMulMemClass.smul_mem _ (pow_mem k.op_mem n))
    refine determined hc (h.exponential ha).op_mem hm ?_
    obtain ⟨Z,hz,hZ⟩ := Multiplier.lift_series k.bound k.op k.op_step (vacuum Q).val
    have ht := (h.exponential ha).op_apply _ _ hz
    have hv : project Q (vacuum Q).val = vacuum Q :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
    rw [hv,hj] at ht hZ
    rw [ht,hZ]
  rw [he]
  exact series_tail k.op_norm

end TraceAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
