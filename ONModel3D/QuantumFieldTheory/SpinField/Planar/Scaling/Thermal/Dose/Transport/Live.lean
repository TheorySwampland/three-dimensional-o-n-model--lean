module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Mode

/-! Discard the purely constant terms before applying any tree
estimate. They can occur only for an all-thermal word. The estimate
of the resulting centering uses one copy of the wall cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K m : ℕ} {x : I → LatticeBond} {z : I} {c : ℝ}

def live (g : I → I) (q : I → Prop) (K : ℕ) : Finset (Choice I) :=
  (choices g q K).filter fun p => (leftover g p.1).Nonempty

theorem piece_bounded (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (flag : Bool) (j : Fin 2) (z : I) (g : I → I) (s : Finset I) :
    IsBoundedObservable (piece ν T M R K x q flag j z g s) := by
  unfold piece
  simp_rw [← prod_coe_sort (leftover g s)]
  exact IsBoundedObservable.prod _ fun _ => body_bounded ..

theorem live_bound (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < c) (hw : Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) c)
    (hm : 0 < m) (hK : Fintype.card I ≤ K) (hd : ∀ i, gap (x i) (x z) ≤ m)
    (q : I → Prop) [DecidablePred q] (flag : Bool) (j : Fin 2) (g : I → I) :
    prediction (body ν T M R K x q flag j univ z) m ≤
      (1+c) * ∑ p ∈ live g q K, |coeff ν T M R x p| *
        prediction (piece ν T M R K x q flag j z g p.1) m := by
  let X := body ν T M R K x q flag j univ z
  let Y := fun p => coeff ν T M R x p • piece ν T M R K x q flag j z g p.1
  let D := (choices g q K).filter fun p => ¬(leftover g p.1).Nonempty
  let b := ∑ p ∈ D, coeff ν T M R x p
  have hb (p) : IsBoundedObservable (Y p) := (piece_bounded ..).smul _
  have he (σ) : X σ = (∑ p ∈ live g q K, Y p) σ + b := by
    unfold X
    rw [expansion g,← sum_filter_add_sum_filter_not _ (fun p =>
      (leftover g p.1).Nonempty)]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun p hp => ?_)
    · exact (Finset.sum_apply σ (live g q K) (fun p σ => Y p σ)).symm
    have h₀ := not_nonempty_iff_eq_empty.mp (mem_filter.mp hp).2
    simp only [piece,h₀,prod_empty,mul_one]
  have hs : DependsOn (∑ p ∈ live g q K, Y p) (box m : Set Site) := by
    intro σ τ h
    apply add_right_cancel (b := b)
    rw [← he,← he]
    exact body_depends (fun i _ => hd i) h
  have hz : b = 0 ∨ (∫ σ, X σ ∂ν.toMeasure) = 0 := by
    by_cases h : ∀ i ∈ (univ : Finset I), q i
    · exact Or.inr (pure_center hν ⟨z,mem_univ _⟩ (by rw [card_univ]; exact hK) h)
    · exact Or.inl (sum_eq_zero fun p hp => (h (no_rest
        (mem_choices.mp (mem_filter.mp hp).1) (mem_filter.mp hp).2)).elim)
  refine (drop_constant hν hm hc hw (.finsetSum _ hb _) hs he hz).trans ?_
  refine mul_le_mul_of_nonneg_left ((prediction_finsetSum_le m Y hb _).trans_eq ?_)
    (by positivity)
  exact sum_congr rfl fun p _ => prediction_smul _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
