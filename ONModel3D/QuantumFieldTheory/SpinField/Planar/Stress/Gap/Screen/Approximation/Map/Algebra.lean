module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Definition

/-! # Expanding a transported magnetic product by its location tuple -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter
open Construction
open Construction.Response (mesh mesh_val)

namespace Monomial

variable {r : ℕ} (P : Monomial r) (f : Site → Site) (w : Site → ℝ)

def mapOn (Y : Finset (Fin P.degree → ↥(shell r))) : Observable :=
  fun σ => ∑ x ∈ Y, ((∏ j, P.weight j (x j).val) * (∏ j, w (x j).val)) *
    ∏ j, (σ (f (x j).val)).val (P.color j)

theorem mapOn_id (Y : Finset (Fin P.degree → ↥(shell r))) :
    P.mapOn id 1 Y = P.sumOn Y := by
  funext σ
  simp only [mapOn, id_eq, Pi.one_apply, Finset.prod_const_one, mul_one, sumOn]

theorem mapOn_univ : P.mapOn f w Finset.univ = P.mapEval f w := by
  funext σ
  simp only [mapOn, mapEval, Fintype.prod_sum, Finset.prod_mul_distrib, mul_assoc]

theorem mapEval_id : P.mapEval id 1 = P.eval := by
  rw [← P.mapOn_univ, P.mapOn_id, P.sumOn_univ]

theorem continuous_mapOn (Y : Finset (Fin P.degree → ↥(shell r))) :
    Continuous (P.mapOn f w Y) :=
  continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_spinProduct (N := 2) P.color (fun i => f (x i).val))

theorem continuous_mapEval : Continuous (P.mapEval f w) := by
  rw [← mapOn_univ]
  exact continuous_mapOn _ _ _ _

theorem integral_mapOn (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : Finset (Fin P.degree → ↥(shell r))) :
    (∫ σ, P.mapOn f w Y σ ∂ν.toMeasure) =
      ∑ x ∈ Y, (∏ i, P.weight i (x i).val) * ((∏ i, w (x i).val) *
        spinMoment ν P.color (fun i => f (x i).val)) := by
  unfold mapOn
  rw [integral_finsetSum _ (fun x _ =>
    ((continuous_spinProduct (N := 2) P.color (fun i => f (x i).val)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _)]
  simp only [integral_const_mul, spinMoment, mul_assoc]

theorem integral_sumOn (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : Finset (Fin P.degree → ↥(shell r))) :
    (∫ σ, P.sumOn Y σ ∂ν.toMeasure) =
      ∑ x ∈ Y, (∏ i, P.weight i (x i).val) * spinMoment ν P.color (fun i => (x i).val) := by
  rw [← P.mapOn_id, P.integral_mapOn]
  simp only [id_eq, Pi.one_apply, Finset.prod_const_one, one_mul]

theorem split_mapOn (ν : ProbabilityMeasure (SpinConfiguration 2))
    (p : (Fin P.degree → ↥(shell r)) → Prop) [DecidablePred p] :
    (∫ σ, P.mapEval f w σ ∂ν.toMeasure) =
      (∫ σ, P.mapOn f w (Finset.univ.filter p) σ ∂ν.toMeasure) +
      (∫ σ, P.mapOn f w (Finset.univ.filter fun x => ¬p x) σ ∂ν.toMeasure) := by
  rw [← P.mapOn_univ, P.integral_mapOn, P.integral_mapOn, P.integral_mapOn]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- Concatenation retains each color and its own scalar window. -/
def pair (Q : Monomial r) : Monomial r where
  degree := P.degree + Q.degree
  color := Fin.append P.color Q.color
  weight := Fin.append P.weight Q.weight
  support := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · rw [Fin.append_left]
      exact P.support i
    · rw [Fin.append_right]
      exact Q.support j

theorem pair_bound {ν : ProbabilityMeasure (SpinConfiguration 2)} {d : ℕ} {C : ℝ}
    {P Q : Monomial r} (hp : P.Bound ν d C) (hq : Q.Bound ν d C) :
    (P.pair Q).Bound ν (d+d) C := by
  refine ⟨Nat.add_le_add hp.degree hq.degree, ?_⟩
  change ∀ i : Fin (P.degree + Q.degree), ∀ x,
    |Fin.append P.weight Q.weight i x| ≤ C / Report.unit ν r
  refine Fin.addCases (fun i => ?_) (fun j => ?_)
  · rw [Fin.append_left]
    exact hp.weight i
  · rw [Fin.append_right]
    exact hq.weight j

theorem pair_mapEval (Q : Monomial r) (σ : SpinConfiguration 2) :
    (P.pair Q).mapEval f w σ = P.mapEval f w σ * Q.mapEval f w σ := by
  change (∏ i : Fin (P.degree + Q.degree), ∑ x : ↥(shell r),
    Fin.append P.weight Q.weight i x.val *
      (w x.val * (σ (f x.val)).val (Fin.append P.color Q.color i))) = _
  rw [Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · rw [Fin.append_left P.weight Q.weight]
    exact congrArg (fun c : Fin 2 => ∑ x : ↥(shell r),
      P.weight i x.val * (w x.val * (σ (f x.val)).val c)) (Fin.append_left P.color Q.color i)
  · rw [Fin.append_right P.weight Q.weight]
    exact congrArg (fun c : Fin 2 => ∑ x : ↥(shell r),
      Q.weight i x.val * (w x.val * (σ (f x.val)).val c)) (Fin.append_right P.color Q.color i)

theorem pair_eval (Q : Monomial r) (σ : SpinConfiguration 2) :
    (P.pair Q).eval σ = P.eval σ * Q.eval σ := by
  rw [← mapEval_id, pair_mapEval, mapEval_id, mapEval_id]

end Monomial

theorem Poly.mapEval_id {r : ℕ} (P : Poly r) : P.mapEval id 1 = P.eval := by
  funext σ
  simp only [mapEval, Monomial.mapEval_id, eval]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
