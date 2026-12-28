module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-!
# A moving mirror determines a null source

Changing the mesh to a fixed positive observation radius preserves
the shrinking support and all smaller prediction bounds. Detection
therefore applies at every such radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace PointSource

variable {U V : PointSource n}

def sub (U V : PointSource n) : PointSource n where
  X j := U.X j - V.X j
  r j := max (U.r j) (V.r j)
  bounded j := (U.bounded j).sub (V.bounded j)
  support j := by
    simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using!
      dependsOn_box_combination (U.support j) (V.support j) 1 (-1)
  shrinks k := by
    filter_upwards [U.shrinks k, V.shrinks k] with j h₁ h₂
    rw [mul_max_of_nonneg _ _ (Nat.zero_le k)]
    exact max_le h₁ h₂

theorem Degree.sub (hu : U.Degree p) (hv : V.Degree p) : (U.sub V).Degree p := by
  obtain ⟨A, hA, ha⟩ := hu
  obtain ⟨B, hB, hb⟩ := hv
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [ha, hb] with u h₁ h₂
  filter_upwards [h₁, h₂] with j hj hk
  have h := prediction_add_le (U.bounded j) ((V.bounded j).smul (-1)) ⌊u * n j⌋₊
  rw [prediction_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  rw [add_mul]
  exact h.trans (add_le_add hj hk)

theorem fraction_twice (hn : Tendsto n atTop atTop) (hu : 0 < u) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun j => (mesh (n j)).val * (⌊w * ⌊u * n j⌋₊⌋₊ : ℝ)) atTop (𝓝 (w * u)) := by
  let N := fun j => ⌊u * n j⌋₊
  have hg : Tendsto N atTop atTop := fraction_grows hn hu
  refine ((fraction_limit hg hw).mul (fraction_limit hn hu)).congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with j hj
  change (mesh (N j)).val * (⌊w * N j⌋₊ : ℝ) * ((mesh (n j)).val * N j) = _
  rw [mesh_val hj]
  change _ = (mesh (n j)).val * (⌊w * N j⌋₊ : ℝ)
  have hp : (N j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  field_simp

theorem Degree.null_of_moving (hd : V.Degree p) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hm : ∀ (r : ℕ → ℕ) (b : ℝ), 0 < b →
      Tendsto (fun j => (mesh (n j)).val * r j) atTop (𝓝 b) →
      Tendsto (fun j => Shell.mirror ν (V.X j) (r j)) atTop (𝓝 0)) : V.Null := by
  intro u hu
  refine Shell.detects hν ht _ V.r V.X (fraction_grows hn hu) V.bounded V.support ?_ ?_ ?_
  · intro k
    have hl := (V.support_vanishes hn).const_mul (k : ℝ)
    rw [mul_zero] at hl
    filter_upwards [hl.eventually_lt (fraction_limit hn hu) hu] with j hj
    rw [mul_left_comm] at hj
    have hh := (mul_lt_mul_iff_right₀ (mesh (n j)).property).mp hj
    exact_mod_cast hh.le
  · intro w hw _
    obtain ⟨B, _, hb⟩ := hd.bounded_at_radius hn ht (mul_pos hw hu) (fraction_twice hn hu hw)
    exact ⟨B, hb⟩
  · intro w hw _
    exact hm _ _ (mul_pos hw hu) (fraction_twice hn hu hw)

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
