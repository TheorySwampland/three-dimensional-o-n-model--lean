module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Reconstruction gives full translation and rotation invariance
of the separated pair for a moving-temperature limit, even before
any homogeneity has been proved. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Rigid (line)
open FirstZero.Ball (RealWord word_limit)
open Collision (PairLimit radius_eq_length pair)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

variable {S : LatticeFamily} {P : FieldLaw 2} {x y : Point 2}

theorem chart (hS : IsRawField S) (hP : P ∈ family S) :
    Crossing.Coulomb.Chart (Equator.Magnetic.kernel P) := by
  obtain ⟨_,_,_,h⟩ := hP
  have he : P.map (fun ω => (1:ℝ) • ω) = P := by
    simp only [one_smul]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [he] using (Crossing.Coulomb.moving_chart h hS one_pos).1

theorem pair_limit (hS : IsRawField S) (hP : P ∈ family S) :
    PairLimit P (fun x y => 2 * Equator.Magnetic.kernel P 2 ![0,0] ![x,y]) := by
  obtain ⟨_,_,hr⟩ := family_reconstructs hS hP
  obtain ⟨_,hk,_⟩ := FirstZero.Ball.exists_analytic hr
  have hK := Equator.Magnetic.represents hr.1 hk
  intro x y hxy f g r hr' hf hg
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  have hb : ∀ n k, IsUnitBumpAt (![f n,g n] k) (![x,y] k) (r n) := by
    intro n k
    fin_cases k
    · exact hf n
    · exact hg n
  simpa only [RealWord,mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    pair,windowPair] using! (word_limit hr.1 hK ![0,0] hi hr' hb).const_mul 2

theorem radial (hS : IsRawField S) (hP : P ∈ family S) (hxy : x ≠ y) :
    Equator.Magnetic.kernel P 2 ![0,0] ![x,y] = line P (radius (x-y)) := by
  obtain ⟨Q,hQ,he⟩ := NonGaussian.Harmonic.Magnetic.axis (x-y)
  have hh := FirstZero.Heat.motion (family_reconstructs hS hP) (pair_limit hS hP) hxy hQ
  rw [he,← radius_eq_length] at hh
  exact mul_left_cancel₀ two_ne_zero hh

theorem spatial_radial (hS : IsRawField S) (hP : P ∈ family S) :
    Harmonic.Spectrum.Radial (Equator.Rigid.spatial P) := by
  intro X
  by_cases hx : X = 0
  · subst X
    simp [Harmonic.Magnetic.length,Harmonic.Pair.axisPoint]
  have he := radial hS hP hx
  rw [sub_zero,radius_eq_length] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
