module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From digits to true angles

In a finite cube the spins on every set have a bounded positive density.
The Shannon conditional information of the digits therefore tends to
the conditional information of the angles. The single-site terms and
the entropy of the empty grid cancel in this combination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open MeasureTheory InformationTheory Filter StatisticalMechanics UniqueCFT.Entropy
open scoped ENNReal Topology
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Plane (place data block layer sample)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {P : Finset Site}
  {A B Z E D : Finset Sweep.Site}

theorem flat_union (A B : Finset Sweep.Site) : flat (A ∪ B) = flat A ∪ flat B :=
  Finset.image_union _ _

theorem flat_mono (h : A ⊆ B) : flat A ⊆ flat B := Finset.image_subset_image h

theorem flat_disjoint (h : Disjoint A B) : Disjoint (flat A) (flat B) :=
  (Finset.disjoint_image Plane.Bridge.place_inj).mpr h

theorem flat_box (h : A ⊆ layer n) : flat A ⊆ box n := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have hl := Fintype.mem_piFinset.mp (h ha)
  refine Fintype.mem_piFinset.mpr fun i => ?_
  fin_cases i
  · exact Finset.mem_Icc.mpr ⟨by simp [place], by simp [place]⟩
  · exact hl 0
  · exact hl 1

/-- The marginal law on a set has a finite relative entropy. -/
def Fine (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : Finset Site) : Prop :=
  ν.toMeasure.map (read P) ≪ reference 2 P ∧
    klDiv (ν.toMeasure.map (read P)) (reference 2 P) ≠ ⊤

theorem fits_fine {w : Volume.Weight} (h : w.Fits ν P) : Fine ν P := by
  have hm := (continuous_read (N := 2) P).measurable
  have : IsProbabilityMeasure (ν.toMeasure.map (read (N := 2) P)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ha : ν.toMeasure.map (read P) ≪ reference 2 P :=
    h.marginal ▸ withDensity_absolutelyContinuous _ _
  have hr : (ν.toMeasure.map (read P)).rnDeriv (reference 2 P) =ᵐ[reference 2 P]
      fun η => ENNReal.ofReal (w.table P η) := by
    rw [h.marginal]
    exact Measure.rnDeriv_withDensity _ (w.continuous_table P).measurable.ennreal_ofReal
  have hc := (w.continuous_table P).log fun η => (w.table_pos P η).ne'
  refine ⟨ha, klDiv_ne_top ha ?_⟩
  have hi : Integrable (fun η => Real.log (w.table P η)) (ν.toMeasure.map (read P)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hi.congr ?_
  filter_upwards [ha.ae_eq hr] with η hη
  rw [llr, hη, ENNReal.toReal_ofReal (w.table_pos P η).le]

theorem sample_fine (h : P ⊆ box n) : Fine (sample n) P := fits_fine (Volume.cube_fits h)

theorem shannon_limit (h : Fine ν (flat A)) :
    Tendsto (fun k => shannon (data ν) (block k A) + ∑ x ∈ flat A, site ν k x) atTop
      (𝓝 (entropy ν (flat A))) := by
  have : IsProbabilityMeasure (ν.toMeasure.map (read (N := 2) (flat A))) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_read _).measurable.aemeasurable).mpr inferInstance
  have hl := refine_limit h.1 (measurable_table A) (table_mono A) (table_full A)
  have ht := ((ENNReal.tendsto_toReal h.2).comp hl).neg
  refine ht.congr fun k => ?_
  exact (shannon_eq h.1 k).symm

/-- The digits of disjoint planar sets carry in the limit the
conditional information of the angles. -/
theorem information_limit (hze : Disjoint Z E) (hd : Disjoint (Z ∪ E) D)
    (h : ∀ A ⊆ Z ∪ E ∪ D, Fine ν (flat A)) :
    Tendsto (fun k => shannon (data ν) (block k (Z ∪ E)) + shannon (data ν) (block k (Z ∪ D)) -
      shannon (data ν) (block k (Z ∪ E ∪ D)) - shannon (data ν) (block k Z)) atTop
      (𝓝 (cmi ν (flat Z) (flat E) (flat D))) := by
  have hzd : Disjoint Z D := hd.mono_left Finset.subset_union_left
  have h₁ := shannon_limit (h (Z ∪ E) Finset.subset_union_left)
  have h₂ := shannon_limit (h (Z ∪ D)
    (Finset.union_subset_union_left Finset.subset_union_left))
  have h₃ := shannon_limit (h (Z ∪ E ∪ D) (Finset.Subset.refl _))
  have h₄ := shannon_limit (h Z (Finset.subset_union_left.trans Finset.subset_union_left))
  have hl := ((h₁.add h₂).sub h₃).sub h₄
  simp only [flat_union] at hl
  refine (hl.congr fun k => ?_).trans_eq (by rw [cmi])
  rw [Finset.sum_union (flat_disjoint hze), Finset.sum_union (flat_disjoint hzd),
    ← flat_union Z E, Finset.sum_union (flat_disjoint hd), flat_union,
    Finset.sum_union (flat_disjoint hze)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
