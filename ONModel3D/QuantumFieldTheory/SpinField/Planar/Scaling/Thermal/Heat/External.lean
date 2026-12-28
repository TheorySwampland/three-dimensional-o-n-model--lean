module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.DoseWord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Radial

/-! Construct the measured thermal response for an actual dipole.
The only limits with a heat insertion are the separated, directionwise
bond covariances. The moving unmarked mean follows from the magnetic
field limits and the dilation identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory Set NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Reheat (kernel profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {ℓ : ℕ → ℕ}
    {P Q : FieldLaw 2}

/-- The reference magnetic denominator is held fixed throughout the
dose interpolation. Here `U w` denotes the field at dose `t+w`. -/
structure DipoleData (h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P) where
  U : ℝ → FieldLaw 2
  zero : U 0 = P
  field : ∀ w : ℝ, 0 ≤ w → HasFieldLimit atTop
    (fun i => law (Reheat.row (Unit.T ν) (t+w) (ℓ i)) S
      (probeUnit ν S p) (reciprocal (ℓ i) (h.pos i))) (U w)
  pair : Kernel.Position
  separated : pair.1 ≠ pair.2
  y : ℝ
  a : ℝ
  exponent : 0 < y
  weight : 0 ≤ a
  change : ∀ x ∈ Icc (0 : ℝ) 1,
    kernel (U (increment t y x)) (pair.1 - pair.2) =
      (1+x)^a * profile P ((1+x) * radius (pair.1 - pair.2))
  region : Set (Point 2)
  z : Point 2
  density : ℝ → Point 2 → ℝ
  domain : IsOpen region
  full : ∀ᵐ v ∂volume, v ∈ region
  inside : z ∈ region
  continuous : ContinuousOn (Function.uncurry density) (Ici 0 ×ˢ region)
  bond : ∀ w : ℝ, 0 ≤ w → ∀ v ∈ region, ∀ j : Fin 3,
    Tendsto (fun i =>
      let b := reciprocal (ℓ i) (h.pos i)
      outerUnit (probeUnit ν S p) (profile P (radius (pair.1 - pair.2))) b *
        (ProbabilityTheory.covariance (cosine (outerWord b pair))
          (bondValue 2 (Collision.cell b v,j)) (Reheat.row (Unit.T ν) (t+w) (ℓ i)).toMeasure /
          Unit.p ν (ℓ i))) atTop (𝓝 (density w v))

namespace DipoleData

variable {h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P}

def marking (d : DipoleData h) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 < t)
    (hg : Relative (profile P)) : Marking ν t ℓ where
  length := h.pos
  A i := outerUnit (probeUnit ν S p) (profile P (radius (d.pair.1 - d.pair.2)))
    (reciprocal (ℓ i) (h.pos i))
  word i := outerWord (reciprocal (ℓ i) (h.pos i)) d.pair
  C w := kernel (d.U w) (d.pair.1 - d.pair.2) / profile P (radius (d.pair.1 - d.pair.2))
  radial x := profile P ((1+x) * radius (d.pair.1 - d.pair.2)) /
    profile P (radius (d.pair.1 - d.pair.2))
  y := d.y
  a := d.a
  U := d.region
  z := d.z
  kernel := d.density
  dose := ht
  exponent := d.exponent
  weight := d.weight
  realization := dipole_realization hν hS hp h.strict h.pos hT ht.le d.field d.separated
    (hg.positive _ (radius_pos (sub_ne_zero.mpr d.separated)))
  normalized := by
    have hn := sub_ne_zero.mpr d.separated
    have h₀ := d.change 0 (left_mem_Icc.mpr zero_le_one)
    simp only [increment,add_zero,Real.one_rpow,sub_self,mul_zero,one_mul] at h₀
    rw [h₀, div_self (hg.positive _ (radius_pos hn)).ne']
  dilation := fun x hx => by rw [d.change x hx, mul_div_assoc]
  domain := d.domain
  full := d.full
  inside := d.inside
  continuous := d.continuous
  bond := d.bond

/-- Uniform total response with no hypothesis on the integrals at
large distance. The value of the exponent is attached to the measured
thermal word. -/
theorem total (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 < t)
    (hg : Relative (profile P)) :
    ∃ K > (0:ℝ), ∀ d : DipoleData h, Integrable (d.density 0) ∧
      (∫ z, d.density 0 z) ≤ K / (3*t*d.y) := by
  obtain ⟨K,hK,hb⟩ := dipole_total hν hS hp h hT ht.le hg
  exact ⟨K,hK,fun d => hb (d.marking hν hS hp hT ht hg)
    _ (radius_pos (sub_ne_zero.mpr d.separated)) (fun _ _ => rfl)⟩

end DipoleData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
