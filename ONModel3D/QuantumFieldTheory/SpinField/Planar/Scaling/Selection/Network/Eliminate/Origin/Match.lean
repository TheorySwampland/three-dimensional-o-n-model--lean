module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Trial
import Mathlib.Tactic.Positivity

/-! Gaussian magnetic tables for both cuts of the fixed annulus.
Each accuracy uses a single finite design. Only its bounded heights
vary with the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology InnerProductSpace

/-- Choose the design first and the radius second. The result holds
for all sufficiently large radii, without selecting a field limit. -/
theorem matched {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (m : ℕ → ℕ) (d : ∀ j, Design (m j)) (u : ∀ j, ℕ → Fin (m j) → ℝ),
      (∀ j s i, u j s i ∈ Set.Icc 1 2) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ j in atTop, ∀ᶠ s : ℕ in atTop,
        ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 s)), IsAnnulusLaw 256 s π ∧
          matchingError 256 s π Noise.gaussian ((d j).coeff ν s (u j s)) ≤ δ := by
  classical
  let ε (j : ℕ) : ℝ := 1 / ((j:ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose m d h using fun j => trial hν (show 0 < ε j by unfold ε; positivity)
  let P (j s : ℕ) (u : Fin (m j) → ℝ) :=
    (∀ i, u i ∈ Set.Icc 1 2) ∧
    ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 s)), IsAnnulusLaw 256 s π ∧
      matchingError 256 s π Noise.gaussian ((d j).coeff ν s u) ≤ ε j
  let u (j s : ℕ) := if hh : ∃ f, P j s f then hh.choose else fun _ => (1:ℝ)
  have hu (j s) (hh : ∃ f, P j s f) : P j s (u j s) := by
    rw [show u j s = hh.choose from dite_eq_left hh]
    exact hh.choose_spec
  refine ⟨m,d,u,?_,?_⟩
  · intro j s i
    by_cases hh : ∃ f, P j s f
    · exact (hu j s hh).1 i
    · rw [show u j s = fun _ => (1:ℝ) from dite_eq_right hh]
      exact ⟨le_rfl,one_le_two⟩
  · intro δ hδ
    filter_upwards [he.eventually_le_const hδ] with j hj
    filter_upwards [h j] with s hs
    obtain ⟨π,hπ,hb⟩ := (hu j s hs).2
    exact ⟨π,hπ,hb.trans hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
