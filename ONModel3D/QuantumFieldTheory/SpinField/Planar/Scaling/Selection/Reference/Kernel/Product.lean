module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Trim
public import Mathlib.Analysis.Analytic.Constructions

/-! Complete the posterior product by adjoining the linear and constant terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Finset Meet Meet.Posterior
open Path.Series (trim trim_eq trim_series composition_eq)
open scoped Topology

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : FormalMultilinearSeries ℝ E E} {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {u : F} {N : ℕ}

def mixed (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) :
    FormalMultilinearSeries ℝ (Layers E F) F
  | 0 => 0
  | k+1 => cross L k

/-- Full product of the posterior with a displaced reading of the next layer. -/
def product (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) (u : F) :=
  (ContinuousLinearMap.apply ℝ F u).compFormalMultilinearSeries
    (L.compContinuousLinearMap (potential E F)) + mixed L

theorem cross_eq {L' : FormalMultilinearSeries ℝ E (F →L[ℝ] F)} {n : ℕ}
    (h : L n = L' n) : cross L n = cross L' n := by
  have he : L.compContinuousLinearMap (potential E F) n =
      L'.compContinuousLinearMap (potential E F) n := by
    apply ContinuousMultilinearMap.ext
    intro v
    change L n (potential E F ∘ v) = L' n (potential E F ∘ v)
    rw [h]
  rw [cross,cross,he]

theorem trim_product (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) (u : F)
    {k : ℕ} (hk : k ≤ N) : product (trim L N) u k = product L u k := by
  have he : (trim L N).compContinuousLinearMap (potential E F) k =
      L.compContinuousLinearMap (potential E F) k := by
    apply ContinuousMultilinearMap.ext
    intro v
    change trim L N k (potential E F ∘ v) = L k (potential E F ∘ v)
    rw [trim_eq hk]
  simp only [product,FormalMultilinearSeries.add_apply,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,he]
  cases k with
  | zero => rfl
  | succ k => rw [mixed,mixed,cross_eq (trim_eq (p := L) (show k ≤ N by omega))]

theorem mixed_finite (h : ∀ n, N ≤ n → L n = 0) :
    ∀ n, N+1 ≤ n → mixed L n = 0 := by
  rintro (_|n) hn
  · omega
  have he : cross L n = cross 0 n := cross_eq (h n (by omega))
  rw [mixed,he]
  apply ContinuousMultilinearMap.ext
  intro v
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr rfl)
  change (0 : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) n
    (fun j => (v (e (.inl j))).1.1) (v (e (.inr 0))).2.2 = 0
  rfl

theorem mixed_series (h : ∀ n, N ≤ n → L n = 0) :
    HasFPowerSeriesAt (fun z : Layers E F => L.sum z.1.1 z.2.2) (mixed L) 0 := by
  have he : (fun z : Layers E F => L.sum z.1.1 z.2.2) = (mixed L).sum := by
    funext z
    rw [L.sum_of_finite h,(mixed L).sum_of_finite (mixed_finite h),
      FormalMultilinearSeries.partialSum,FormalMultilinearSeries.partialSum,sum_range_succ']
    simp only [mixed,cross_diag,_root_.zero_apply,add_zero,_root_.sum_apply]
  rw [he]
  exact ((mixed L).hasFiniteFPowerSeriesOnBall_of_finite (mixed_finite h)).hasFPowerSeriesAt

theorem product_series (h : ∀ n, N ≤ n → L n = 0) (u : F) :
    HasFPowerSeriesAt (fun z : Layers E F => L.sum z.1.1 (u + z.2.2)) (product L u) 0 := by
  have hp : HasFPowerSeriesAt L.sum L (potential E F 0) := by
    rw [map_zero]
    exact (L.hasFiniteFPowerSeriesOnBall_of_finite h).hasFPowerSeriesAt
  obtain ⟨_,hs⟩ := hp.compContinuousLinearMap
  have hh := ((ContinuousLinearMap.apply ℝ F u).comp_hasFPowerSeriesOnBall hs).hasFPowerSeriesAt
  simpa only [product,Pi.add_def,Function.comp_def,map_add] using! hh.add (mixed_series h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
