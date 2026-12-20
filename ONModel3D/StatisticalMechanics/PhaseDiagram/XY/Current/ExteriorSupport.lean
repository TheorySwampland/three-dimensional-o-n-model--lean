module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.ExteriorSplit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyKernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropySupport

/-! The finite windows determine the conditional law given all exterior
coordinates. Its positive atoms include every admissible finite change,
simultaneously for all finite regions and all choices inside them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory ProbabilityTheory

variable {β : ℝ}

def exteriorKernel (hβ : 0 < β) (S : Finset Site) : Kernel (Exterior S) (Region S S) :=
  (localKernel hβ S).comap (exteriorInterface S) (measurable_exteriorInterface S)

instance (hβ : 0 < β) (S : Finset Site) : IsMarkovKernel (exteriorKernel hβ S) := by
  unfold exteriorKernel
  infer_instance

theorem localKL_splitNetwork (hβ : 0 < β) (P : Measure Network) [IsFiniteMeasure P]
    (S : Finset Site)
    (hk : ∀ (F : Finset (ExteriorIndex S)) (h : interfaceFields S ⊆ F),
      localKL (P.map (readWindow F))
        ((localKernel hβ S).comap (windowInterface h) (measurable_windowInterface h)) = 0) :
    localKL (P.map (splitNetwork S)) (exteriorKernel hβ S) = 0 := by
  let : Nonempty (Region S S) := ⟨emptyRegion S⟩
  let J := interfaceFields S
  let K := (localKernel hβ S).comap (windowInterface (Finset.Subset.refl J))
    (measurable_windowInterface (Finset.Subset.refl J))
  refine localKL_eq_zero_of_finite_windows (A := ExteriorValue S)
    (P.map (splitNetwork S)) J K ?_
  intro F h
  rw [Measure.map_map ((F.measurable_restrict (X := ExteriorValue S)).prodMap measurable_id)
    (measurable_splitNetwork S)]
  exact hk F h

theorem splitNetwork_eq_compProd (hβ : 0 < β) (P : Measure Network) [IsFiniteMeasure P]
    (S : Finset Site)
    (hk : ∀ (F : Finset (ExteriorIndex S)) (h : interfaceFields S ⊆ F),
      localKL (P.map (readWindow F))
        ((localKernel hβ S).comap (windowInterface h) (measurable_windowInterface h)) = 0) :
    P.map (splitNetwork S) = P.map (readExterior S) ⊗ₘ exteriorKernel hβ S := by
  have h := (localKL_eq_zero_iff _ _).mp (localKL_splitNetwork hβ P S hk)
  rw [Measure.fst,Measure.map_map measurable_fst (measurable_splitNetwork S)] at h
  exact h

theorem ae_replacements_of_windows (hβ : 0 < β) (P : Measure Network) [IsFiniteMeasure P]
    (hk : ∀ (S : Finset Site) (F : Finset (ExteriorIndex S)) (h : interfaceFields S ⊆ F),
      localKL (P.map (readWindow F))
        ((localKernel hβ S).comap (windowInterface h) (measurable_windowInterface h)) = 0)
    {A : Network → Prop} (hA : ∀ᵐ ω ∂P, A ω) :
    ∀ᵐ ω ∂P, ∀ η, IsReplacement ω η → A η := by
  have h := ae_all_replacements (E := Exterior) (Y := fun S => Region S S)
    P splitNetwork joinNetwork measurable_splitNetwork measurable_joinNetwork
    (fun S => Eventually.of_forall (joinNetwork_split S)) (exteriorKernel hβ)
    (fun S => localKL_splitNetwork hβ P S (hk S)) hA
  filter_upwards [h] with ω hω
  rintro η ⟨ha,S,he,hx⟩
  have hv := ha.localValid S
  rw [readInterface_congr he] at hv
  have ht := hω S (readRegion S S η) (localKernel_ne_zero_of_valid hβ hv)
  change A (joinNetwork S (readExterior S ω,readRegion S S η)) at ht
  rwa [joinNetwork_replacement he hx] at ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
