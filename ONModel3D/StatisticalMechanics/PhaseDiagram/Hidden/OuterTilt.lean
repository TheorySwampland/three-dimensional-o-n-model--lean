module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Bond
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondLaw
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Factor

/-! Factor a finite bond tilt into a positive weight on the projection
and the plane tilt in continuity/resample.md, lines 124–138. The same
decomposition recovers the plane bonds from the projection and the
full bond field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr)

variable {N : ℕ+} {i j : Fin N}

theorem bondValue_split (hij : i ≠ j) (e : LatticeBond) (σ : SpinConfiguration N) :
    bondValue N e σ =
      ⟪(pr i j σ e.1).val,(pr i j σ (target e)).val⟫_ℝ + planeBond i j e σ := by
  rw [bondValue_apply,Amplitude.split_inner hij,add_assoc]
  rfl

theorem exists_plane_weight (hij : i ≠ j) (H : C(Record i j,ℝ)) (hH : ∀ U, 0 ≤ H U)
    (S : Finset LatticeBond) (d : LatticeBond → ℝ) :
    ∃ K : C(Record i j,ℝ), (∀ U, 0 ≤ K U) ∧ ∀ σ,
      H (pr i j σ) * bondTilt N S d σ = weighted K (planeTilt i j S d) σ := by
  let G (U : Record i j) := ∑ e ∈ S, d e * ⟪(U e.1).val,(U (target e)).val⟫_ℝ
  have hc (x : Site) : Continuous (fun U : Record i j => (U x).val) :=
    continuous_subtypeVal.comp (continuous_apply x)
  have hG : Continuous G := continuous_finsetSum _ fun e _ =>
    ((hc e.1).inner (𝕜 := ℝ) (hc (target e))).const_mul (d e)
  let K : C(Record i j,ℝ) := ⟨fun U => H U * Real.exp (-G U),H.continuous.mul hG.neg.rexp⟩
  refine ⟨K,fun U => mul_nonneg (hH U) (Real.exp_pos _).le,fun σ => ?_⟩
  rw [bondTilt_apply,weighted_apply,planeTilt_apply]
  simp only [K,ContinuousMap.coe_mk,G,bondValue_split hij,mul_add,Finset.sum_add_distrib,
    neg_add,Real.exp_add,mul_assoc]

theorem planeBond_eq_of_bondField (hij : i ≠ j) {σ τ : SpinConfiguration N}
    (hp : pr i j σ = pr i j τ) (he : bondField N σ = bondField N τ) (e : LatticeBond) :
    planeBond i j e σ = planeBond i j e τ := by
  have h : bondValue N e σ = bondValue N e τ := congrArg Subtype.val (congrFun he e)
  rw [bondValue_split hij,bondValue_split hij,hp] at h
  exact add_left_cancel h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
