module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayMoment

/-!
# A common cost for the projected displacement array

Integrate each summand in the free cube before reindexing the finite
sum. The internal average contracts the first absolute moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory

variable {ν : Grid.Law} {r : ℕ} {W : Site → Observable} {H : ℝ}

theorem projectArray_bounded (p : Part) (h : ∀ u ∈ box r, IsBoundedObservable (W u))
    {u : Site} (hu : u ∈ box r) : IsBoundedObservable (projectArray p W u) := by
  refine IsBoundedObservable.sum _ fun g =>
    ((h _ (permuteCell_back_mem g hu)).internalAverage.reindex (permuteCell g)).smul _

theorem projectArray_support (p : Part) (h : ∀ u ∈ box r, DependsOn (W u) (box r : Set Site))
    {u : Site} (hu : u ∈ box r) : DependsOn (projectArray p W u) (box r : Set Site) := by
  intro σ τ he
  refine Finset.sum_congr rfl fun g _ => congrArg (cellWeight p g * ·) ?_
  exact internalAverage_dependsOn (h _ (permuteCell_back_mem g hu))
    fun _ hv => he _ (permuteCell_mem g hv)

private theorem rotated_mass {X : Observable} (g : CubeAction)
    (hb : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    (∫ σ, |internalAverage X (σ ∘ permuteCell g)| ∂(freeCube r).toMeasure) ≤
      ∫ σ, |X σ| ∂(freeCube r).toMeasure := by
  exact (integral_signedPermutation (freeCube_cubic r) g.1 g.2 hb.internalAverage.abs.1).le.trans
    (integral_internalAverage_abs_le hb hs)

theorem RawArrayBound.project_mass (h : RawArrayBound ν r W H) (p : Part) :
    (∑ u ∈ box r, ∫ σ, |projectArray p W u σ| ∂(freeCube r).toMeasure) ≤ projectCost p * H := by
  let μ := (freeCube r).toMeasure
  let J (u) := ∫ σ, |W u σ| ∂μ
  have hb (u) (hu : u ∈ box r) : (∫ σ, |projectArray p W u σ| ∂μ) ≤
      ∑ g : CubeAction, |cellWeight p g| * J ((permuteCell g).symm u) := by
    let Y (g : CubeAction) : Observable := fun σ =>
      cellWeight p g * internalAverage (W ((permuteCell g).symm u)) (σ ∘ permuteCell g)
    have hi (g) (_ : g ∈ Finset.univ) : Integrable (fun σ => |Y g σ|) μ :=
      (((h.bounded _ (permuteCell_back_mem g hu)).internalAverage.reindex
        (permuteCell g)).integrable _).const_mul (cellWeight p g) |>.abs
    refine (integral_mono ((projectArray_bounded p h.bounded hu).abs.integrable _)
      (integrable_finsetSum _ hi) (fun σ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [integral_finsetSum _ hi]
    refine Finset.sum_le_sum fun g _ => ?_
    simp only [Y, abs_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (rotated_mass g (h.bounded _ (permuteCell_back_mem g hu))
      (h.localize _ (permuteCell_back_mem g hu)).dependsOn) (abs_nonneg _)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_comm, projectCost, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.mul_sum, ← sum_permuteCell g r]
  simp only [Equiv.symm_apply_apply]
  exact mul_le_mul_of_nonneg_left h.mass (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
