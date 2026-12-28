module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Response

/-!
# A common second-moment bound on the full lattice and in finite free cubes
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}

open Construction

theorem endpoints {r : ℕ} (hr : 0 < r) (i : Fin 3) (e : LatticeBond) (he : e ∈ bonds r i) :
    e.1 ∈ box (6*r-1) ∧ target e ∈ box (6*r-1) := by
  have hm : e ∈ incidentBonds (box (2*r)) := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact mem_incident.mpr (.inl hx)
  have hs := (Critical.Activation.neighborhood_box (2*r)).trans
    (Critical.Cut.box_subset (by omega : 2*r+1 ≤ 6*r-1))
  exact ⟨hs (endpoints_mem hm).1, hs (endpoints_mem hm).2⟩

def UniformGap : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
    Deficit (box (6*r-1)) (bonds r i) (direction r i) C

def Both (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
    (∫ σ, (gibbsAverage (box (6*r-1)) (J r i) σ)^2 ∂ν.toMeasure) ≤ D ∧
    ∀ k : ℕ, 6*r ≤ k →
      (∫ σ, (gibbsAverage (box (6*r-1)) (J r i) σ)^2 ∂(freeCube k).toMeasure) ≤ D

theorem UniformGap.both {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hg : UniformGap) (hν : IsFreeBoundaryState betaChi ν) : Both ν := by
  obtain ⟨C, hc, hh⟩ := hg
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with r h hr i
  rw [J_eq]
  refine ⟨((h i).full hc (endpoints hr i) hν).trans (le_add_of_nonneg_right zero_le_one),
    fun k hk => ?_⟩
  exact ((h i).volume hc (endpoints hr i)
    (freeCube_interior (by omega : 0 < k) (by omega))).trans (le_add_of_nonneg_right zero_le_one)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
