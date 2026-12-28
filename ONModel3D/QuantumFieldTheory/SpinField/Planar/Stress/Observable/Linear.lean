module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-!
# Linear operations within one cubic type

Combining two probes retains their common cubic type and requires only
the larger of their two support radii. This applies in particular when
subtracting a measured multiple of the fixed reference probe.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Filter MeasureTheory

variable {X Y : Observable} {c : Part}

theorem IsBoundedObservable.add (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    IsBoundedObservable (X + Y) := by
  obtain ⟨C, hC⟩ := hX.2
  obtain ⟨D, hD⟩ := hY.2
  exact ⟨hX.1.add hY.1, C + D,
    fun σ => (abs_add_le (X σ) (Y σ)).trans (add_le_add (hC σ) (hD σ))⟩

theorem IsBoundedObservable.sub (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    IsBoundedObservable (X - Y) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hX.add (hY.smul (-1))

theorem dependsOn_box_mono {r R : ℕ} (h : r ≤ R) (hX : DependsOn X (box r : Set Site)) :
    DependsOn X (box R : Set Site) := by
  apply hX.mono
  intro x hx
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro k
  have := hx k
  omega

theorem dependsOn_box_combination {r R : ℕ} (hX : DependsOn X (box r : Set Site))
    (hY : DependsOn Y (box R : Set Site)) (a b : ℝ) :
    DependsOn (a • X + b • Y) (box (max r R) : Set Site) := by
  intro σ τ h
  simp only [Pi.add_apply, Pi.smul_apply, dependsOn_box_mono (le_max_left r R) hX h,
    dependsOn_box_mono (le_max_right r R) hY h]

theorem project_add (c : Part) (X Y : Observable) :
    project c (X + Y) = project c X + project c Y := by
  funext σ
  simp only [project, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem project_smul (c : Part) (a : ℝ) (X : Observable) :
    project c (a • X) = a • project c X := by
  funext σ
  simp only [project, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]

theorem project_sub (c : Part) (X Y : Observable) :
    project c (X - Y) = project c X - project c Y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y, project_add, project_smul, neg_one_smul,
    sub_eq_add_neg]

theorem Admissible.combination (hX : Admissible c X) (hY : Admissible c Y) (a b : ℝ) :
    Admissible c (a • X + b • Y) := by
  have h := ((IsBoundedObservable.of_admissible hX).smul a).add
    ((IsBoundedObservable.of_admissible hY).smul b)
  obtain ⟨_, _, ⟨r, hr⟩, hO, hp⟩ := hX
  obtain ⟨_, _, ⟨R, hR⟩, hO', hp'⟩ := hY
  refine ⟨h.1, h.2, ⟨max r R, dependsOn_box_combination hr hR a b⟩, ?_, ?_⟩
  · intro O σ τ hστ
    simp only [Pi.add_apply, Pi.smul_apply, hO O σ τ hστ, hO' O σ τ hστ]
  · rw [project_add, project_smul, project_smul, hp, hp']

theorem Admissible.smul (hX : Admissible c X) (a : ℝ) : Admissible c (a • X) := by
  simpa only [zero_smul, add_zero] using hX.combination hX a 0

theorem Admissible.add (hX : Admissible c X) (hY : Admissible c Y) :
    Admissible c (X + Y) := by
  simpa only [one_smul] using hX.combination hY 1 1

theorem Admissible.sub (hX : Admissible c X) (hY : Admissible c Y) :
    Admissible c (X - Y) := by
  simpa only [sub_eq_add_neg, one_smul, neg_one_smul] using hX.combination hY 1 (-1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
