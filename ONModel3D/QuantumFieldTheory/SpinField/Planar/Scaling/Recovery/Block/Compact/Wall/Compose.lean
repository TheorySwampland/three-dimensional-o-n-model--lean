module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Compose.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Trace
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! The product of two separating densities, integrated against the
actual law on the intermediate configuration, represents every test
of the inner window and the complete far exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open LayerBridge.Exterior (read continuous_read continuous_ratio ratio ratio_pos)
open NonGaussian (betaChi)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (channel_on_boundary)
open Cell (information)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A D E : Finset Site}
  {K R : Ω × Ω → ℝ}

theorem merge (hd : D ⊆ E)
    (hK : Represents ν.toMeasure (information (A : Set Site)) (information (D : Set Site)ᶜ) K)
    (hR : Represents ν.toMeasure (information ((neighborhood D \ D : Finset Site) : Set Site))
      (information (E : Set Site)ᶜ) R)
    (hc : Continuous K) (hr : Continuous R) (hk : ∀ q, 0 ≤ K q)
    (ha : ∀ σ, DependsOn (fun ω => K (σ,ω)) ((neighborhood D \ D : Finset Site) : Set Site)) :
    Represents ν.toMeasure (information (A : Set Site)) (information (E : Set Site)ᶜ)
      (fun q => ∫ ω, K (q.1,ω) * R (ω,q.2) ∂ν.toMeasure) := by
  intro F hf hb
  have he : information (E : Set Site)ᶜ ≤ information (D : Set Site)ᶜ :=
    information_mono (Set.compl_subset_compl.mpr hd)
  have hm : Measurable F :=
    hf.mono (MeasurableSpace.prod_mono (Cell.information_le _) (Cell.information_le _)) le_rfl
  refine (hK F (hf.mono (MeasurableSpace.prod_mono le_rfl he) le_rfl) hb).trans ?_
  exact combine hR hc hr hk ha hm (fun σ => hf.comp measurable_prodMk_left) hb

theorem Edge.compose (hK : Edge ν A D K) (hR : Edge ν (neighborhood D \ D) E R)
    (hd : D ⊆ E) :
    Represents ν.toMeasure (information (A : Set Site)) (information (E : Set Site)ᶜ)
      (fun q => ∫ ω, K (q.1,ω) * R (ω,q.2) ∂ν.toMeasure) :=
  merge hd hK.joint.test hR.joint.test hK.continuous hR.continuous hK.joint.nonneg hK.right

def value (ν : ProbabilityMeasure Ω) (A D : Finset Site) (q : Ω × Ω) :=
  ratio betaChi D A ν (q.2,read A q.1)

theorem value_continuous (ν : ProbabilityMeasure Ω) (A D : Finset Site) :
    Continuous (value ν A D) :=
  (continuous_ratio betaChi D A ν).comp
    (continuous_snd.prodMk ((continuous_read A).comp continuous_fst))

theorem compose (hν : IsFreeBoundaryState betaChi ν) (hav : A ⊆ D)
    (hde : D ⊆ E) (hhe : neighborhood D \ D ⊆ E) :
    Represents ν.toMeasure (information (A : Set Site)) (information (E : Set Site)ᶜ)
      (fun q => ∫ ω, value ν A D (q.1,ω) * value ν (neighborhood D \ D) E (ω,q.2)
        ∂ν.toMeasure) :=
  merge hde (fun F hF _ => test (inRegion_of_gibbs (free_isGibbs hν) D) hav F hF)
    (fun F hF _ => test (inRegion_of_gibbs (free_isGibbs hν) E) hhe F hF)
    (value_continuous ν _ _) (value_continuous ν _ _) (fun _ => (ratio_pos ..).le)
    (fun σ _ _ he => channel_on_boundary betaChi ν hav he (read A σ))

theorem package (hν : IsFreeBoundaryState betaChi ν) (hav : A ⊆ D)
    (hde : D ⊆ E) (hhe : neighborhood D \ D ⊆ E) :
    ∃ K R, Edge ν A D K ∧ Edge ν (neighborhood D \ D) E R ∧
      Represents ν.toMeasure (information (A : Set Site)) (information (E : Set Site)ᶜ)
        (fun q => ∫ ω, K (q.1,ω) * R (ω,q.2) ∂ν.toMeasure) := by
  obtain ⟨K,hK⟩ := exists_edge hν hav
  obtain ⟨R,hR⟩ := exists_edge hν hhe
  exact ⟨K,R,hK,hR,hK.compose hR hde⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Wall
end
