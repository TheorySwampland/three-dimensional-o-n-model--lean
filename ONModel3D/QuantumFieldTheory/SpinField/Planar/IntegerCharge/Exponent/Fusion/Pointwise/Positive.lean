module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Matrix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Sample

/-! A finite positive-time family admits local lattice representatives at
every sufficiently fine mesh. Their reflected products have separated
positions, so the entire quadratic form passes to the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Critical Scaling Scaling.Collision NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Basic
open scoped Topology ComplexConjugate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem reflected_limit (h : Magnetic ν S z μ Δ) {u v : Marks}
    (hu : Above u) (hv : Above v) :
    Tendsto (fun n => ∫ σ, conj (value z n u (flip σ)) * value z n v σ ∂ν.toMeasure)
      atTop (𝓝 (spin ν z (reflected u + v))) := by
  refine (sample_limit h (pair_nodup hu hv)).congr fun n => ?_
  exact integral_congr_ae (Eventually.of_forall (value_pair z n hu v))

theorem positive (h : Magnetic ν S z μ Δ) : SpinPositive (spin ν z) := by
  intro l u c hu
  let H := fun n : ℕ => ∑ i, ∑ j, conj (c i) * c j *
    (∫ σ, conj (value z n (u i) (flip σ)) * value z n (u j) σ ∂ν.toMeasure)
  have ht : Tendsto H atTop
      (𝓝 (∑ i, ∑ j, conj (c i) * c j * spin ν z (reflected (u i) + u j))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (reflected_limit h (hu i) (hu j)).const_mul _
  have hl : ∀ᶠ n in atTop, ∀ i, Local (value z n (u i)) :=
    eventually_all.mpr fun i => local_value z (hu i)
  have hp : ∀ᶠ n in atTop, (H n).im = 0 ∧ 0 ≤ (H n).re :=
    hl.mono fun n hn => matrix h.free (F := fun i => value z n (u i)) hn c
  exact ⟨tendsto_nhds_unique_of_eventuallyEq ((Complex.continuous_im.tendsto _).comp ht)
    tendsto_const_nhds (hp.mono fun _ hn => hn.1),
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (hp.mono fun _ hn => hn.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
