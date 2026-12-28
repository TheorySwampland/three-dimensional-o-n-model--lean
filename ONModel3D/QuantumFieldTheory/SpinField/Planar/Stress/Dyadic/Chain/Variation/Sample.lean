module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build

/-!
# Cell integration as a linear operation on window profiles

The finite spin sum and the integral use the same box and normalization
as the actual grid. No derivative is taken of cell membership.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram

def cellArgument (k ℓ : ℝ) (z : Point 2) (v : Site) (t : Point 2) : Point 2 :=
  (k / ℓ) • (Grid.embed v + t - z)

def cellFactor (ν : Grid.Law) (k ℓ u : ℝ) : ℝ :=
  Real.sqrt u * Real.sqrt (k ^ 3) * Grid.normalization ν ℓ

theorem cellArgument_continuous (k ℓ : ℝ) (z : Point 2) (v : Site) :
    Continuous (cellArgument k ℓ z v) := by
  unfold cellArgument
  fun_prop

def cellForm (ν : Grid.Law) (k ℓ u : ℝ) (z : Point 2) (v : Site) :
    C(Point 2, ℝ) →ₗ[ℝ] ℝ where
  toFun f := cellFactor ν k ℓ u * ∫ t in Response.Cell.cube, f (cellArgument k ℓ z v t)
  map_add' f g := by
    have hi (h : C(Point 2, ℝ)) : IntegrableOn (fun t => h (cellArgument k ℓ z v t))
        Response.Cell.cube :=
      (h.continuous.comp (cellArgument_continuous k ℓ z v)).continuousOn.integrableOn_compact
        Response.Cell.compact_cube
    simp only [ContinuousMap.add_apply, integral_add (hi f) (hi g), mul_add]
  map_smul' d f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, RingHom.id_apply]
    ring

def sample (ν : Grid.Law) (r : ℕ) (k ℓ u : ℝ) (z : Point 2) (i : Fin 2) :
    C(Point 2, ℝ) →ₗ[ℝ] C(SpinConfiguration 2, ℝ) where
  toFun f := ⟨Signal.field (box r) (fun v => cellForm ν k ℓ u z v f) i,
    Signal.continuous_field _ _ _⟩
  map_add' f g := by
    ext σ
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, Signal.field, map_add,
      add_mul, Finset.sum_add_distrib]
  map_smul' d f := by
    ext σ
    simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, Signal.field, map_smul,
      smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

def sensorFunction (W : Grid.Window) (k : ℝ) (g : SpinGroup 3) (a : Option Label) :
    C(Point 2, ℝ) :=
  ⟨W.profile k a g, (W.continuous_profile k a).comp (continuous_const.prodMk continuous_id)⟩

theorem sample_sensor (ν : Grid.Law) (r : ℕ) (k ℓ u : ℝ) (z : Point 2) (i : Fin 2)
    (W : Grid.Window) (g : SpinGroup 3) (a : Option Label) :
    ⇑(sample ν r k ℓ u z i (sensorFunction W k g a)) =
      W.channel ν r k ℓ g u z a i := rfl

def secondFunction (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y : Motion) : C(Point 2, ℝ) :=
  ⟨orderedProfile W k g x X Y, continuous_orderedProfile W k g x X Y⟩

theorem secondFunction_bracket (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (a b : Label) :
    secondFunction W k g x (probe b) (probe a) - secondFunction W k g x (probe a) (probe b) =
      ∑ c, value (globalProbe x c) (bracket (probe a) (probe b)) •
        sensorFunction W k g (some c) := by
  ext y
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    secondFunction, sensorFunction, ContinuousMap.coe_mk, smul_eq_mul, profile_bracket,
    generator_basis]

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
