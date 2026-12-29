module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound

/-! Componentwise prediction of a tensor contracted with a bounded
strain. Only second derivatives of the potential enter this bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress Stress.Fixed QFTInfra.Foundation

variable {K D : ℝ} {L : ℕ}

theorem strain_bound (B : Potential) (p : Point 2)
    (hB : ∀ i j, ‖iteratedFDeriv ℝ 2 (B i j) p‖ ≤ K) (i j : Fin 3) :
    |Stress.strain (velocity B) p i j| ≤ 6*K := by
  have he (i j : Fin 3) :
      |fderiv ℝ (velocity B i) p (Pi.single j 1)| ≤ 6*K := by
    have h := entry_bound B p (n := 1) hB i
    rw [norm_iteratedFDeriv_one] at h
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (velocity B i) p).le_opNorm _).trans
      (by rw [Pi.norm_single,norm_one,mul_one]; exact h)
  rw [Stress.strain,Matrix.of_apply,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((abs_add_le ..).trans ((add_le_add (he j i) (he i j)).trans_eq (by ring)))

theorem contracted (U : Raw) (T : Stress.Tensor) (hK : 0 ≤ K) (hL : 0 < L)
    (hT : ∀ i j, |T i j| ≤ K) (hb : ∀ i j, IsBoundedObservable (fun ω => U ω i j))
    (hu : ∀ i j, (L:ℝ)^3 * prediction (fun ω => U ω i j) L ≤ D) :
    prediction (fun ω => contraction T (U ω)) L ≤ (9 * D) * K / (L:ℝ)^3 := by
  let F (i j : Fin 3) : Observable := T i j • (fun ω => U ω i j)
  have hf (i j) : IsBoundedObservable (F i j) := (hb i j).smul _
  have he : (fun ω => contraction T (U ω)) = ∑ i, ∑ j, F i j := by
    funext ω
    simp only [contraction,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  have h₁ (i j) : prediction (F i j) L ≤ K * (D / (L:ℝ)^3) := by
    unfold F
    rw [prediction_smul]
    exact mul_le_mul (hT i j) ((le_div_iff₀' (by positivity)).mpr (hu i j))
      (prediction_nonneg _ _) hK
  have h₂ (i) := (prediction_finsetSum_le L (F i) (hf i) Finset.univ).trans
    (Finset.sum_le_sum (fun j _ => h₁ i j))
  refine (prediction_finsetSum_le L (fun i => ∑ j, F i j)
    (fun i => IsBoundedObservable.finsetSum _ (hf i) _) Finset.univ).trans ?_
  refine (Finset.sum_le_sum (fun i _ => h₂ i)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
