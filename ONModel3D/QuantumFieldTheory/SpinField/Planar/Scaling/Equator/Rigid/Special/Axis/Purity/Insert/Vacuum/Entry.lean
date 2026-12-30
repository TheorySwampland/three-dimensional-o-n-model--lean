module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Monic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import NonzeroQFT.AngularVolume

/-! Testing the reflected table with independent probability bumps
recovers the reflection pairing in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt isOpen_setOf_injective_config)
open Selection.Network.Eliminate.Origin.Cap.Traction (mirror)
open Radial.Element (wordEntry)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)
variable {m : ℕ} {z : Fin m → Location} {a ρ : ℝ}
variable {F : ℕ → Fin m → RealTest} {r : ℕ → ℝ}

private theorem reverse_continuous : Continuous (reverseTime 2) := by
  rw [reverse_eq]
  exact (Matrix.mulVecLin mirror).continuous_of_finiteDimensional

theorem entry_limit (l : Fin m → Fin 2) (hz : Function.Injective z)
    (hv : ∀ i, z i ∈ ball 0 ρ) (ha : ρ < a) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ j i, IsUnitBumpAt (F j i) (raised a z i) (r j)) :
    Tendsto (fun j => wordEntry g.Q l (F j) a (monic l z)) atTop
      (𝓝 (factor g.Q m * pairing g.Q a (monic l z))) := by
  let V := {x : Fin m → Location | Function.Injective x} ∩
    ⋂ i, {x : Fin m → Location | 0 < x i 0}
  have ho : IsOpen V := (isOpen_setOf_injective_config 2 m).inter
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply 0).comp (continuous_apply i)))
  have hx : raised a z ∈ V :=
    ⟨raised_injective hz a, Set.mem_iInter.mpr (raised_positive hv ha)⟩
  let Z := placed a (monic l z)
  let G (x : Fin m → Location) := Table.value (normalizedKernel g.Q) (monic l (reverseTime 2 ∘ x) * Z)
  have hc : ContinuousOn G V := by
    intro x hx
    have ht : Continuous (fun y : Fin m → Location => reverseTime 2 ∘ y) :=
      continuous_pi fun i => reverse_continuous.comp (continuous_apply i)
    refine Radial.Element.tends_value g (future (clean_monic l hz hv) ha) l
      (Radial.Element.reverse_injective.comp hx.1) ?_ (ht.continuousWithinAt)
    intro i
    have hp : 0 < x i 0 := Set.mem_iInter.mp hx.2 i
    change ¬ 0 < reverseTime 2 (x i) 0
    simpa only [reverseTime, ite_true] using not_lt.mpr (neg_nonpos.mpr hp.le)
  have ht := (FirstZero.Ball.integrate_limit_open ho hc hx hr hb).const_mul (factor g.Q m)
  have he : G (raised a z) = pairing g.Q a (monic l z) := by
    simp only [G, Z, pairing, placed_monic, reflected_monic]
  rw [he] at ht
  refine ht.congr fun j => ?_
  rw [FirstZero.Ball.integrate, ← integral_const_mul, wordEntry]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
