module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Placed

/-! The weighted law with its source outside a finite box admits a
conditional redraw of the exterior. The complete rim stays fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

variable {I : Finset Site}

def collar (I : Finset Site) : Set Site := (I : Set Site) ∪ rim I

theorem rim_out (I : Finset Site) : (rim I : Set Site) ⊆ (I : Set Site)ᶜ :=
  fun _ h => (Finset.mem_sdiff.mp h).2

theorem collar_overlap (I : Finset Site) :
    collar I ∩ (I : Set Site)ᶜ = (rim I : Set Site) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter Set.subset_union_right (rim_out I))
  rintro x ⟨hx,hx'⟩
  exact hx.resolve_left hx'

theorem collar_reset (I : Finset Site) : Resets (collar I) (rim I) := by
  refine (Resets.finite I).complement.reverse (collar_overlap I).le fun x => ?_
  by_cases h : x ∈ I
  · exact .inl (.inl h)
  exact .inr h

theorem outside_placement (A : Set Site) (hz : IsBoundedObservable Z)
    (hn : ∀ σ, 0 ≤ Z σ) (hd : DependsOn Z B) :
    Placed A B (Retreat.tilt Z) := by
  obtain ⟨hm,M,hM⟩ := hz
  let c := |M|+1
  have hc : 0 < c := by unfold c; positivity
  let W : Reading := fun σ => Z σ / c
  have hv : Valid W := by
    refine ⟨hm.div_const _,fun σ => ⟨div_nonneg (hn σ) hc.le,(div_le_one hc).mpr ?_⟩⟩
    exact (le_abs_self _).trans ((hM σ).trans ((le_abs_self M).trans
      (le_add_of_nonneg_right zero_le_one)))
  refine ⟨1,W,c,⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩,hv,
    fun _ _ _ => rfl,fun _ _ h => congrArg (· / c) (hd h),fun X => ?_⟩
  rw [tilted hm hn,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.one_apply,one_mul,W,← mul_assoc,mul_div_cancel₀ _ hc.ne']

theorem exterior_side (hz : IsBoundedObservable Z)
    (hn : ∀ σ, 0 ≤ Z σ) (hd : DependsOn Z (I : Set Site)ᶜ) :
    Patch.Side (collar I) (I : Set Site)ᶜ Set.univ (Retreat.tilt Z) :=
  (outside_placement _ hz hn hd).side (collar_reset I) (collar_overlap I).ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
