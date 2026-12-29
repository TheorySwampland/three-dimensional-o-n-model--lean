module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! The diameter includes every scale and every pairwise distance.
At unit diameter, a bounded volume penalty prevents any positive
scale from approaching zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume

open QFTInfra.Foundation

variable {ι : Type*} [Fintype ι]

/-- The candidates for the diameter, including zero for an empty network. -/
def diameterEntry (z : ι → Point 2) (s : ι → ℝ) : Option (ι ⊕ (ι × ι)) → ℝ
  | none => 0
  | some (.inl i) => s i
  | some (.inr (i, j)) => radius (z i - z j)

/-- The maximum of zero, the scales, and the Euclidean distances. -/
def diameter (z : ι → Point 2) (s : ι → ℝ) : ℝ :=
  ⨆ k, diameterEntry z s k

theorem diameter_nonneg (z : ι → Point 2) (s : ι → ℝ) : 0 ≤ diameter z s :=
  le_ciSup (Set.finite_range (diameterEntry z s)).bddAbove none

theorem size_le (z : ι → Point 2) (s : ι → ℝ) (i : ι) : s i ≤ diameter z s :=
  le_ciSup (Set.finite_range (diameterEntry z s)).bddAbove (some (.inl i))

theorem distance_le (z : ι → Point 2) (s : ι → ℝ) (i j : ι) :
    radius (z i - z j) ≤ diameter z s :=
  le_ciSup (Set.finite_range (diameterEntry z s)).bddAbove (some (.inr (i, j)))

omit [Fintype ι] in
theorem diameter_le (z : ι → Point 2) (s : ι → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hs : ∀ i, s i ≤ D) (hz : ∀ i j, radius (z i - z j) ≤ D) :
    diameter z s ≤ D := by
  unfold diameter
  apply ciSup_le
  rintro (_ | i | ⟨i, j⟩)
  · exact hD
  · exact hs i
  · exact hz i j

@[simp] theorem diameter_empty [IsEmpty ι] (z : ι → Point 2) (s : ι → ℝ) :
    diameter z s = 0 :=
  le_antisymm (diameter_le z s le_rfl (fun i => isEmptyElim i) (fun i => isEmptyElim i))
    (diameter_nonneg z s)

theorem measurable_diameter {A : Type*} [MeasurableSpace A]
    {z : A → ι → Point 2} {s : A → ι → ℝ}
    (hz : Measurable z) (hs : Measurable s) :
    Measurable (fun x => diameter (z x) (s x)) := by
  unfold diameter
  refine Measurable.iSup fun k => ?_
  rcases k with _ | i | ⟨i, j⟩
  · exact measurable_const
  · exact (measurable_pi_apply i).comp hs
  · exact Stress.Geometry.continuous_radius.measurable.comp
      (((measurable_pi_apply i).comp hz).sub ((measurable_pi_apply j).comp hz))

omit [Fintype ι] in
theorem diameter_translate (z : ι → Point 2) (s : ι → ℝ) (b : Point 2) :
    diameter (fun i => z i + b) s = diameter z s := by
  unfold diameter
  congr 1
  funext k
  rcases k with _ | i | ⟨i, j⟩ <;> simp [diameterEntry, add_sub_add_right_eq_sub]

theorem diameter_scale (z : ι → Point 2) (s : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    diameter (fun i => a • z i) (fun i => a * s i) = a * diameter z s := by
  apply le_antisymm
  · refine diameter_le _ _ (mul_nonneg ha.le (diameter_nonneg z s))
      (fun i => mul_le_mul_of_nonneg_left (size_le z s i) ha.le) ?_
    intro i j
    rw [← smul_sub, Stress.Geometry.radius_smul ha.le]
    exact mul_le_mul_of_nonneg_left (distance_le z s i j) ha.le
  · apply (le_div_iff₀' ha).mp
    refine diameter_le _ _ (div_nonneg (diameter_nonneg _ _) ha.le) ?_ ?_
    · intro i
      exact (le_div_iff₀' ha).mpr (size_le (fun j => a • z j) (fun j => a * s j) i)
    · intro i j
      apply (le_div_iff₀' ha).mpr
      rw [← Stress.Geometry.radius_smul ha.le, smul_sub]
      exact distance_le (fun k => a • z k) (fun k => a * s k) i j

theorem scale_lower (z : ι → Point 2) (s : ι → ℝ) {M : ℝ}
    (hs : ∀ i, 0 < s i) (hD : diameter z s = 1) (hM : omega z s 1 ≤ M) (i : ι) :
    Real.exp (-M / unitVolume) ≤ s i := by
  have hi : s i ≤ 1 := hD ▸ size_le z s i
  have hm := (log_le z s 1 hs i hi).trans hM
  have hh := (le_div_iff₀' unitVolume_pos).mpr hm
  rw [one_div, Real.log_inv] at hh
  have hlog : -(M / unitVolume) ≤ Real.log (s i) := neg_le.mp hh
  simpa only [neg_div, Real.exp_log (hs i)] using Real.exp_le_exp.mpr hlog

theorem scale_lower_of_budget (z : ι → Point 2) (s : ι → ℝ) {Λ M : ℝ}
    (hs : ∀ i, 0 < s i) (hD : diameter z s = 1)
    (hΩ : omega z s (diameter z s) ≤ Λ) (hΛ : Λ ≤ M) (i : ι) :
    Real.exp (-M / unitVolume) ≤ s i := by
  apply scale_lower z s hs hD _ i
  simpa only [hD] using hΩ.trans hΛ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume
end
