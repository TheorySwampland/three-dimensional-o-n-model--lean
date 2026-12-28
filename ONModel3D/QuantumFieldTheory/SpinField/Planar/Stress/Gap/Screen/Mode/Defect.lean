module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Matching
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # A bilinear comparison for finite sums of local readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Mode

open scoped InnerProductSpace

variable {E I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : E →L[ℝ] E}
    {A B ε : ℝ} {X Y : Observable} {u v : E}

def defect (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : E →L[ℝ] E)
    (X : Observable) (u : E) (Y : Observable) (v : E) :=
  (∫ σ, X σ * Y σ ∂ν.toMeasure) - ⟪u, T v⟫_ℝ

theorem defect_left {s : Finset I} {c : I → ℝ} {F : I → Observable} {w : I → E}
    (hc : ∑ i ∈ s, |c i| ≤ A) (he : 0 ≤ ε)
    (hf : ∀ i, Continuous (F i)) (hy : Continuous Y)
    (h : ∀ i ∈ s, |defect ν T (F i) (w i) Y v| ≤ ε) :
    |defect ν T (fun σ => ∑ i ∈ s, c i * F i σ) (∑ i ∈ s, c i • w i) Y v| ≤ A * ε := by
  have hi (i : I) (_ : i ∈ s) :
      Integrable (fun σ => c i * F i σ * Y σ) ν.toMeasure :=
    ((continuous_const.mul (hf i)).mul hy).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold defect
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ hi, sum_inner]
  simp only [mul_assoc, integral_const_mul, real_inner_smul_left, ← Finset.sum_sub_distrib,
    ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc he)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi' =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (h i hi') (abs_nonneg _))

theorem defect_right {s : Finset I} {c : I → ℝ} {F : I → Observable} {w : I → E}
    (hc : ∑ i ∈ s, |c i| ≤ A) (he : 0 ≤ ε)
    (hx : Continuous X) (hf : ∀ i, Continuous (F i))
    (h : ∀ i ∈ s, |defect ν T X u (F i) (w i)| ≤ ε) :
    |defect ν T X u (fun σ => ∑ i ∈ s, c i * F i σ) (∑ i ∈ s, c i • w i)| ≤ A * ε := by
  have hi (i : I) (_ : i ∈ s) :
      Integrable (fun σ => X σ * (c i * F i σ)) ν.toMeasure :=
    (hx.mul (continuous_const.mul (hf i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold defect
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ hi, map_sum, inner_sum]
  have hh (i : I) (σ) : X σ * (c i * F i σ) = c i * (X σ * F i σ) := mul_left_comm ..
  simp only [hh, integral_const_mul, map_smul, real_inner_smul_right,
    ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc he)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi' =>
    (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (h i hi') (abs_nonneg _))

theorem defect_both {s : Finset I} {t : Finset J} {c : I → ℝ} {d : J → ℝ}
    {F : I → Observable} {w : I → E} {G : J → Observable} {v : J → E}
    (hc : ∑ i ∈ s, |c i| ≤ A) (hd : ∑ j ∈ t, |d j| ≤ B) (he : 0 ≤ ε)
    (hf : ∀ i, Continuous (F i)) (hg : ∀ j, Continuous (G j))
    (h : ∀ i ∈ s, ∀ j ∈ t, |defect ν T (F i) (w i) (G j) (v j)| ≤ ε) :
    |defect ν T (fun σ => ∑ i ∈ s, c i * F i σ) (∑ i ∈ s, c i • w i)
      (fun σ => ∑ j ∈ t, d j * G j σ) (∑ j ∈ t, d j • v j)| ≤ A * (B * ε) :=
  defect_left hc (mul_nonneg ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hd) he)
    hf (continuous_finsetSum _ fun _ _ => continuous_const.mul (hg _))
    (fun i hi => defect_right hd he (hf i) hg (h i hi))

end Mode

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
