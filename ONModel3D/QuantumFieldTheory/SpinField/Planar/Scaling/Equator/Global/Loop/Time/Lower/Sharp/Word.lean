module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom

/-! Time-zero spin monomials in the physical lattice plane and the half-space representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp

open Set MeasureTheory StatisticalMechanics CenterPlane
open UniqueCFT.Entropy
open Stress.Fixed.Construction.Mesh.Rotation
open Recovery.Plane.Sheet.Mirror.Time (readLp readLp_ae Bounded)
open Equator.Plane (place)
open Light.Plane (Whole)

abbrev Letters := List (Fin 2 × Sweep.Site)

def flat (w : Letters) : Spectrum.HalfWord 0 where
  letters := w.map fun a => (a.1,place a.2)
  safe := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact le_rfl

theorem flat_level (w : Letters) :
    ((flat w).sites : Set Site) ⊆ Stiffness.Markov.level 0 0 := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  rfl

theorem flat_read (w : Letters) :
    Measurable[Recovery.Plane.face] (fun σ => ((flat w).read σ : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_observed (flat w).continuous_read.measurable ((flat w).read_local.mono (flat_level w)))

theorem flat_bound (w : Letters) : Bounded (fun σ => ((flat w).read σ : ℂ)) :=
  ⟨1,fun σ => (Complex.norm_real _).trans_le (Spectrum.evaluate_le _ σ)⟩

def mono (ν : ProbabilityMeasure (SpinConfiguration 2)) (w : Letters) : Whole ν :=
  ⟨readLp ν _ (flat_read w) (flat_bound w),
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_,(flat_read w).stronglyMeasurable,readLp_ae ν _ (flat_read w) (flat_bound w)⟩⟩

theorem mono_ae (ν : ProbabilityMeasure (SpinConfiguration 2)) (w : Letters) :
    ⇑(mono ν w).val =ᵐ[ν.toMeasure] fun σ => ((flat w).read σ : ℂ) :=
  readLp_ae ν _ (flat_read w) (flat_bound w)

end Sharp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
