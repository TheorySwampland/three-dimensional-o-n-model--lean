module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Result

/-! The quadratic form of the covariances for coefficients supported in a cell or in a thin
layer, at a record. See non-gaussianity/positive/coarse.md, the row sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

open scoped Classical in
theorem sum_support_le {S T : Finset Site} (hST : S ⊆ T) {f : Site → ℝ} (hf : ∀ y, 0 ≤ f y)
    {v : ↥S → ℝ} {Q : Site → Prop} (hQ : ∀ y : ↥S, v y ≠ 0 → Q y.val) :
    ∑ y with v y ≠ 0, f y.val ≤ ∑ y ∈ T with Q y, f y := by
  refine (Finset.sum_map (univ.filter fun y => v y ≠ 0) (Function.Embedding.subtype (· ∈ S))
    f).symm.trans_le ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hf y
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
  exact Finset.mem_filter.mpr ⟨hST z.2, hQ z (Finset.mem_filter.mp hz).2⟩

/-- The form for coefficients in a cell and in a layer, both of the relative size `r`. -/
theorem form_support (h : Setting β ν i j) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C > 0, Late i j ν η C₀ fun R => 1 ≤ R ∧ 4 ≤ unit i j ν R ∧
      ∀ s w : ℝ, s ≤ 1 → w ≤ 1 → ∀ r : ℝ, 1/R ≤ r → r ≤ 1 → ∀ v : ↥(slab s w R) → ℝ,
        (∀ x y, v x ≠ 0 → v y ≠ 0 → |((y.val 0 : ℤ) : ℝ) - x.val 0| ≤ r * R) →
          form ν i j _ v ≤ C * unit i j ν R * r ^ (1 - 2 * η) * ∑ x, v x ^ 2 := by
  classical
  obtain ⟨C, hC, R₀, hc⟩ := row_layer h hη hη' C₀
  obtain ⟨R₁, hu⟩ := late_unit h hη hη' C₀
  refine ⟨C, hC, max R₀ R₁, fun R hR hrec => ?_⟩
  obtain ⟨h1, h2⟩ := hu R (le_of_max_le_right hR) hrec
  refine ⟨h1, h2, fun s w hs hw r hr hr' v hv => form_le h fun x hx => ?_⟩
  have hsub : slab s w R ⊆ slab 1 1 R := slab_subset hs hw R
  refine le_trans ?_ (hc R (le_of_max_le_left hR) hrec r hr hr' x.val (hsub x.2))
  refine sum_support_le hsub (f := fun y => link ν.toMeasure (amp i j x.val) (amp i j y))
    (fun y => ?_) fun y hy => hv x y hx hy
  exact link_signal_nonneg h (S := {x.val, y}) ⟨x.val, by simp⟩ ⟨y, by simp⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
