module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Bound

/-! # Pass a fixed-digit displacement bound to two row limits -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Light.Plane Frequency

private theorem displaced_inner_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A X : H →L[ℂ] H) (odd : Bool) (m L : ℕ)
    {T : ℕ → H →L[ℂ] H} {S : H →L[ℂ] H}
    (h : ∀ x y : H, Tendsto (fun d => ⟪x, T d y⟫_ℂ) atTop (𝓝 ⟪x, S y⟫_ℂ)) (x y : H) :
    Tendsto (fun d => ⟪x, displaced A X (T d) odd m L y⟫_ℂ) atTop
      (𝓝 ⟪x, displaced A X S odd m L y⟫_ℂ) := by
  have hleft (j : ℕ) : Tendsto (fun d => ⟪x, (A^(L-j) * X * A^j * T d * A^L) y⟫_ℂ)
      atTop (𝓝 ⟪x, (A^(L-j) * X * A^j * S * A^L) y⟫_ℂ) := by
    have ht := h ((A^(L-j) * X * A^j).adjoint x) ((A^L) y)
    simp only [ContinuousLinearMap.adjoint_inner_left] at ht
    exact ht
  have hright (j : ℕ) : Tendsto (fun d => ⟪x, (A^L * T d * A^j * X * A^(L-j)) y⟫_ℂ)
      atTop (𝓝 ⟪x, (A^L * S * A^j * X * A^(L-j)) y⟫_ℂ) := by
    have ht := h ((A^L).adjoint x) ((A^j * X * A^(L-j)) y)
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
  {B C : Finset UniqueCFT.Entropy.Sweep.Site} {i : ℕ}
  {X Y : Ultra.operators Wave.Layer} {K J R : ℝ}

set_option maxHeartbeats 900000 in
/-- A bound for all fixed replacements of the right insertion passes to its row limit. -/
theorem displaced_rowWeak_right (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hY : rowOn W Y i C) (hJ : ∀ p, ‖Y.val p‖ ≤ J)
    (T : Whole ν →L[ℂ] Whole ν) (odd : Bool) (m L : ℕ)
    (hBound : ∀ S, Fixed hν C J S → ‖displaced (step hν) T S odd m L‖ ≤ R) :
    ‖displaced (step hν) T (rowWeak ν W i Y) odd m L‖ ≤ R := by
  obtain ⟨S, hS, htr⟩ := truncations hν hW hY hJ
  let D := displaced (step hν) T (rowWeak ν W i Y) odd m L
  let D' (d : ℕ) := displaced (step hν) T (S d) odd m L
  have hD (d : ℕ) : ‖D' d‖ ≤ R := hBound (S d) (hS d)
  have hR : 0 ≤ R := (norm_nonneg (D' 0)).trans (hD 0)
  have hlim (x y : Whole ν) :
      Tendsto (fun d => ⟪x, D' d y⟫_ℂ) atTop (𝓝 ⟪x, D y⟫_ℂ) :=
    displaced_inner_right (step hν) T odd m L
      (truncated_weak hν hW hJ htr (fun d => (hS d).bound hν)) x y
  change ‖D‖ ≤ R
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hR fun x y hx hy => ?_
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm]
  apply le_of_tendsto (hlim y x).norm
  refine .of_forall fun d => ?_
  calc
    _ ≤ ‖y‖ * ‖D' d x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖D' d‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((D' d).le_opNorm x) (norm_nonneg _)
    _ = ‖D' d‖ := by rw [hx, hy, mul_one, one_mul]
    _ ≤ R := hD d

/-- A common bound for all fixed replacements passes to both row limits. -/
theorem displaced_rows_bound (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hY : rowOn W Y i C)
    (hK : ∀ p, ‖X.val p‖ ≤ K) (hJ : ∀ p, ‖Y.val p‖ ≤ J) (odd : Bool) (m L : ℕ)
    (hBound : ∀ T S, Fixed hν B K T → Fixed hν C J S →
      ‖displaced (step hν) T S odd m L‖ ≤ R) :
    ‖displaced (step hν) (rowWeak ν W i X) (rowWeak ν W i Y) odd m L‖ ≤ R := by
  apply displaced_rowWeak_right hν hW hY hJ (rowWeak ν W i X) odd m L
  intro S hS
  exact displaced_rowWeak_bound hν hW hX hK S odd m L (fun T hT => hBound T S hT hS)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
