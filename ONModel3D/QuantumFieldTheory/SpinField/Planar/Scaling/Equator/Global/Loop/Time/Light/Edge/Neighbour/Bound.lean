module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Extend

/-! # Transfer a fixed-digit displacement bound to the interior row limit -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Light.Plane Frequency

private theorem displaced_inner_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A Y : H →L[ℂ] H) (odd : Bool) (m L : ℕ)
    {T : ℕ → H →L[ℂ] H} {S : H →L[ℂ] H}
    (h : ∀ x y : H, Tendsto (fun d => ⟪x, T d y⟫_ℂ) atTop (𝓝 ⟪x, S y⟫_ℂ)) (x y : H) :
    Tendsto (fun d => ⟪x, displaced A (T d) Y odd m L y⟫_ℂ) atTop
      (𝓝 ⟪x, displaced A S Y odd m L y⟫_ℂ) := by
  have hleft (j : ℕ) : Tendsto (fun d => ⟪x, (A^(L-j) * T d * A^j * Y * A^L) y⟫_ℂ)
      atTop (𝓝 ⟪x, (A^(L-j) * S * A^j * Y * A^L) y⟫_ℂ) := by
    have ht := h ((A^(L-j)).adjoint x) ((A^j * Y * A^L) y)
    simp only [ContinuousLinearMap.adjoint_inner_left] at ht
    exact ht
  have hright (j : ℕ) : Tendsto (fun d => ⟪x, (A^L * Y * A^j * T d * A^(L-j)) y⟫_ℂ)
      atTop (𝓝 ⟪x, (A^L * Y * A^j * S * A^(L-j)) y⟫_ℂ) := by
    have ht := h ((A^L * Y * A^j).adjoint x) ((A^(L-j)) y)
    simp only [ContinuousLinearMap.adjoint_inner_left] at ht
    exact ht
  have hl := tendsto_finsetSum (Finset.range (100*m+1)) fun j _ =>
    (hleft j).const_mul ((test odd m).coeff j)
  have hr := tendsto_finsetSum (Finset.range (100*m+1)) fun j _ =>
    (hright j).const_mul (Frequency.phase odd * (test odd m).coeff j)
  simp only [displaced_sum, sub_apply, inner_sub_right, sum_apply, inner_sum, smul_apply,
    inner_smul_right]
  exact hl.sub hr

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)}
  {B : Finset UniqueCFT.Entropy.Sweep.Site} {i : ℕ} {X : Ultra.operators Wave.Layer} {K C : ℝ}

set_option maxHeartbeats 900000 in
theorem displaced_rowWeak_bound (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (Y : Whole ν →L[ℂ] Whole ν) (odd : Bool) (m L : ℕ)
    (hBound : ∀ T, Fixed hν B K T → ‖displaced (step hν) T Y odd m L‖ ≤ C) :
    ‖displaced (step hν) (rowWeak ν W i X) Y odd m L‖ ≤ C := by
  obtain ⟨T, hT, htr⟩ := truncations hν hW hX hK
  let D := displaced (step hν) (rowWeak ν W i X) Y odd m L
  let D' (d : ℕ) := displaced (step hν) (T d) Y odd m L
  have hD (d : ℕ) : ‖D' d‖ ≤ C := hBound (T d) (hT d)
  have hC : 0 ≤ C := (norm_nonneg (D' 0)).trans (hD 0)
  have hlim (x y : Whole ν) :
      Tendsto (fun d => ⟪x, D' d y⟫_ℂ) atTop (𝓝 ⟪x, D y⟫_ℂ) :=
    displaced_inner_tendsto (step hν) Y odd m L
      (truncated_weak hν hW hK htr (fun d => (hT d).bound hν)) x y
  change ‖D‖ ≤ C
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun x y hx hy => ?_
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm]
  apply le_of_tendsto (hlim y x).norm
  refine .of_forall fun d => ?_
  calc
    _ ≤ ‖y‖ * ‖D' d x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖D' d‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((D' d).le_opNorm x) (norm_nonneg _)
    _ = ‖D' d‖ := by rw [hx, hy, mul_one, one_mul]
    _ ≤ C := hD d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
