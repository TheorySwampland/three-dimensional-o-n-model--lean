module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Uniform

/-!
# Lattice means converge to the vacuum means

At the cells of distinct points the lattice means of spin words converge
along the full sequence of resolutions, so the limits have all properties
which center the functional.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT Filter
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ} {w : Word}

theorem letter_spin (z : Spacing → Spacing) (r : ℕ) (i : Fin 2) (p : Point 2)
    (σ : SpinConfiguration 2) :
    letter z r (.inl i, p) σ = (z (mesh r)).val * (σ (cell (mesh r) p)).val i := by
  change (z (mesh r)).val * (σ (cell (mesh r) p + 0)).val i = _
  rw [add_zero]

theorem reading_spin (z : Spacing → Spacing) (r : ℕ) (l : Fin n → Fin 2) (y : Config 2 n)
    (σ : SpinConfiguration 2) : reading z r (word (.inl ∘ l) y) σ =
      (z (mesh r)).val ^ n * ∏ i, (σ (cell (mesh r) (y i))).val (l i) := by
  have he : reading z r (word (.inl ∘ l) y) = ∏ i, letter z r (.inl (l i), y i) := by
    unfold reading word
    rw [Multiset.map_map]
    rfl
  rw [he, Finset.prod_apply]
  simp only [letter_spin]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem reading_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : Magnetic w) (hs : Separated w) :
    Tendsto (fun r : ℕ => ∫ σ, reading z r w σ ∂ν.toMeasure) atTop (𝓝 (mean K w)) := by
  obtain ⟨n, l, y, rfl⟩ := exists_word hw
  have hy := (word_separated _ _).mp hs
  rw [mean_word (symmetric hν hS h) l hy]
  have ht := Stress.Fixed.Construction.spinKernelLimit_of_conformal hν hS h n l y hy mesh
    mesh_vanishing (fun r => cell (mesh r) ∘ y)
    (Bound.tendsto_cell mesh_vanishing tendsto_const_nhds)
  refine ht.congr fun r => ?_
  rw [integral_congr_ae (.of_forall fun σ => reading_spin z r l y σ), integral_const_mul]
  rfl

theorem means_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : Magnetic w) (hs : Separated w) :
    means ν z w = mean K w :=
  (reading_tendsto hν hS h hw hs).limUnder_eq

/-- Convergence along the full sequence of resolutions. -/
theorem means_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hw : Magnetic w) (hs : Separated w) :
    Tendsto (fun r : ℕ => ∫ σ, reading z r w σ ∂ν.toMeasure) atTop (𝓝 (means ν z w)) := by
  rw [means_eq hν hS h hw hs]
  exact reading_tendsto hν hS h hw hs

/-- Only the values on separated spin words matter. -/
theorem Mean.congr {E E' : Word → ℝ} (hE : Mean E)
    (he : ∀ w, Magnetic w → Separated w → E' w = E w) : Mean E' where
  shift w x hw hs := by
    rw [he _ (hw.shift x) ((separated_shift x).mpr hs), he _ hw hs]
    exact hE.shift w x hw hs
  flip w hw hs := by
    rw [he _ hw.flip (separated_flip.mpr hs), he _ hw hs]
    exact hE.flip w hw hs
  odd w j hw hs hj := by
    rw [he _ hw hs]
    exact hE.odd w j hw hs hj
  pair i p r hp := by
    rw [he _ ((magnetic_spinAt _ _).add (magnetic_spinAt _ _)) (pair_separated hp)]
    exact hE.pair i p r hp
  dense n l hl y hy U hU := by
    obtain ⟨x, hx, hi, hne⟩ := hE.dense n l hl y hy U hU
    refine ⟨x, hx, hi, ?_⟩
    rwa [he _ (word_magnetic l x) ((word_separated _ _).mpr hi)]

/-- The lattice means center the words of the functional. -/
theorem means_mean (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Mean (means ν z) :=
  (mean_of_limit hν hS h).congr fun _ hw hs => means_eq hν hS h hw hs

/-- The functional centered with lattice means vanishes on all spin words. -/
theorem vanishes_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {D : Word → ℝ} {g q : ℝ}
    (hD : Source (means ν z) D g q) (hw : Magnetic w) (hs : Separated w) : D w = 0 :=
  vanishes (means_mean hν hS h) hD hw hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
