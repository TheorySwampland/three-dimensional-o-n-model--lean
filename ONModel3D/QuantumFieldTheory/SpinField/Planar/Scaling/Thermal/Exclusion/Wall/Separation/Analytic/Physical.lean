module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Center

/-! The vertical first Ward relation suffices for real analyticity
of a moving pair in the presence of a fixed exterior angular table.
The coefficient, integration domain and polarization labels are fixed
by the spatial cutoff, independently of the lattice realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter MeasureTheory
open scoped Topology
open QFTInfra.Foundation
open Delete.Exterior.Shell (region fraction fraction_pos fraction_le area area_finite
  measurable_region)
open Delete.Exterior.Packing (History addOne)
open Delete.Exterior.Packing renaming sites → insertionSites
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {U : Ultrafilter ι} {N : ι → ℝ} {x : ℝ}
    {W : ι → Stress.Fixed.Observable} {f : ℝ → ι → ℝ}

abbrev shell := region (Point 2)

/-- The velocity constant accounts for the choice of local spatial
unit. The original test is kept as a spectator at all stress sites. -/
def VerticalWard (U : Ultrafilter ι) (N : ι → ℝ) (W : ι → Stress.Fixed.Observable)
    (f : ℝ → ι → ℝ) (x : ℝ) : Prop :=
  ∃ (D r M B : ℝ) (F : Marks → ℝ → ι → ℝ),
    0 < r ∧ r ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ B ∧
    (∀ t ∈ Metric.ball (0:ℝ) r, f (x+t) =ᶠ[(U : Filter ι)] F [] t) ∧
    (∀ s, Distinct s → Within shell s → ∀ t ∈ Metric.ball (0:ℝ) r,
      ∀ᶠ i in (U : Filter ι), Sample (W i) s M B (F s t i)) ∧
    (∀ s, History fraction s → Within shell s → ∀ t ∈ Metric.ball (0:ℝ) r,
      ∀ j, ∀ y ∈ shell, y ∉ insertionSites s →
        Walk.Spatial (U : Filter ι) N (fun z => F ((z,j)::s) t) y) ∧
    ∀ s, History fraction s → Within shell s → ∀ t ∈ Metric.ball (0:ℝ) r,
      Walk.Response (U : Filter ι) N (F s) t
        (∫ y, addOne (table U shell F) s t (transport (matrix D) (test D) s t) y ∂area)

theorem VerticalWard.around (h : VerticalWard U N W f x) (ht : Current.BoundedTwist)
    (hn : Tendsto N (U : Filter ι) atTop) (hw : ∀ i, TestBound (W i) 1) :
    Around (Point 2) (Fin 3) (U : Filter ι) f x := by
  obtain ⟨D,r,M,B,F,hr,hr',hm,hB,hf,hs,hy,he⟩ := h
  obtain ⟨δ,hδ,hk⟩ := smooth D
  let : IsFiniteMeasure ((volume : Measure (Point 2)).restrict shell) := area_finite
  have ho : IsOpen shell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine realize (μ := volume) ht (by simp [Point]) measurable_region fraction_pos fraction_le
    hr hr' hm hB hδ.le hn hw hk hf ?_ ?_ he
  · exact fun s h => hs s (distinct fraction_pos h)
  intro s h hi t ht' j y hy' hne
  exact continuous_entry ht hn hw hB ho (fun u hu hu' => hs u hu hu' t ht')
    (distinct fraction_pos h) hi hy' hne (hy s h hi t ht' j y hy' hne)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
