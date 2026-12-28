module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Kernel

/-! Folding the upper half across an integer plane splits the Gibbs
weight into two square roots. Overwriting spins on the fixed plane
commutes with the two independent choices of the half configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

variable {T I : Type}

def fold (m : Critical.Mirror T) (σ : Config T) (x : T) :=
  if m.flip x ∈ m.side then σ (m.flip x) else σ x

theorem continuous_fold (m : Critical.Mirror T) : Continuous (fold m) := by
  refine continuous_pi fun x => ?_
  by_cases h : m.flip x ∈ m.side
  · simp only [fold, ite_eq_left h]
    exact continuous_apply _
  · simp only [fold, ite_eq_right h]
    exact continuous_apply _

theorem continuous_write (j : I ↪ T) :
    Continuous (uncurry (overwrite (N := 2) j)) := by
  refine continuous_pi fun t => ?_
  by_cases h : t ∈ Set.range j
  · obtain ⟨i,rfl⟩ := h
    simp only [uncurry,overwrite_at]
    exact (continuous_apply i).comp continuous_snd
  · simp only [uncurry,overwrite_outside _ _ _ h]
    exact (continuous_apply t).comp continuous_fst

theorem write_write (j : I ↪ T) (σ : Config T) (x y : Config I) :
    overwrite j (overwrite j σ x) y = overwrite j σ y := by
  funext t
  by_cases h : t ∈ Set.range j
  · obtain ⟨i,rfl⟩ := h
    rw [overwrite_at,overwrite_at]
  · simp only [overwrite_outside _ _ _ h]

variable (m : Critical.Mirror T) {j : I ↪ T}

theorem write_stitch (hj : ∀ i, m.flip (j i) = j i)
    (σ : Config T) (η ζ : Config ↥m.side) (x : Config I) :
    overwrite j (m.stitch σ η ζ) x = m.stitch (overwrite j σ x) η ζ := by
  funext t
  by_cases h : t ∈ Set.range j
  · obtain ⟨i,rfl⟩ := h
    have hi : j i ∉ m.side := fun h => m.disjoint _ h (by rwa [hj i])
    rw [m.stitch_wall _ _ _ hi (by rwa [hj i]),overwrite_at,overwrite_at]
  rw [overwrite_outside _ _ _ h]
  by_cases ht : t ∈ m.side
  · rw [m.stitch_pos _ _ _ ht,m.stitch_pos _ _ _ ht]
  by_cases hu : m.flip t ∈ m.side
  · rw [m.stitch_neg _ _ _ hu,m.stitch_neg _ _ _ hu]
  rw [m.stitch_wall _ _ _ ht hu,m.stitch_wall _ _ _ ht hu,overwrite_outside _ _ _ h]

theorem fold_stitch (σ : Config T) (η ζ : Config ↥m.side) :
    fold m (m.stitch σ η ζ) = m.stitch σ η η := by
  funext t
  unfold fold
  split
  · rename_i h
    rw [m.stitch_pos _ _ _ h,m.stitch_neg _ _ _ h]
  · rename_i h
    exact m.stitch_left _ _ _ _ h

theorem continuous_stitch (m : Critical.Mirror T) (σ : Config T) :
    Continuous (uncurry (m.stitch σ)) := by
  refine (m.continuous_overwrite σ).comp (f := fun p : Config ↥m.side × Config ↥m.side =>
    Sum.elim p.1 p.2) ?_
  refine continuous_pi fun z => ?_
  cases z with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr i => exact (continuous_apply i).comp continuous_snd

section

variable [Fintype T] [Fintype I] {F : Config T → ℝ}

theorem integral_stitch (m : Critical.Mirror T) (j : I ↪ T) (hc : Continuous F)
    (h : ∀ σ : Config T, 0 ≤ ∫ η, ∫ ζ, ∫ x,
      F (overwrite j (m.stitch σ η ζ) x) ∂prior I ∂prior ↥m.side ∂prior ↥m.side) :
    0 ≤ ∫ σ, F σ ∂prior T := by
  let H (σ : Config T) := ∫ x, F (overwrite j σ x) ∂prior I
  have hm : Continuous H :=
    continuous_integral (f := fun σ x => F (overwrite j σ x)) (hc.comp (continuous_write j))
  have hi := hc.integrable_of_hasCompactSupport (μ := prior T) (.of_compactSpace _)
  have hi' := hm.integrable_of_hasCompactSupport (μ := prior T) (.of_compactSpace _)
  have hz : (∫ σ, (F σ - H σ) ∂prior T) = 0 := by
    refine integral_spinProduct_zero_of_overwrite j (hi.sub hi') fun σ => ?_
    have he : Continuous (overwrite (N := 2) j σ) :=
      (continuous_write j).comp (continuous_const.prodMk continuous_id)
    have hx : Continuous (fun x => F (overwrite j σ x)) := hc.comp he
    have hy : Continuous (fun x => H (overwrite j σ x)) := hm.comp he
    rw [integral_sub (hx.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hy.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp [H,write_write]
  rw [integral_sub hi hi'] at hz
  rw [sub_eq_zero.mp hz]
  exact OrderedPhase.Wall.integral_nonneg_of_stitch m hm h

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
