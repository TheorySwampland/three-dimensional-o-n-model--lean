module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Seed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum

/-! Reflect the sampled field exactly on the original lattice. The
operation permutes the signed orbit of both smearing functions. The
sum of the centering constants is independent of the configuration. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open QuantumFieldTheory.SpinField Critical Critical.Interaction
open Planar.Scaling Thermal
open Infrared (Cubic Dipole sample)
open Bond.Single.Outer (seed)
open Collision (hasSum_magnetic)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (CubicLabel latticePoint)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {S : LatticeFamily} {s : ℕ}

private theorem reflected_point (d : Fin 3) (a : Spacing) (x : Site) :
    (CubicLabel.coordinate d).pointEquiv (latticePoint a.val (axisReflection d 0 x)) =
      latticePoint a.val x := by
  funext i
  by_cases hi : i = d <;> simp [CubicLabel.coordinate, latticePoint, axisReflection, hi]

private theorem reflected_magnetic (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) (d : Fin 3) (σ : SpinConfiguration 2) (γ : Cubic) (g : RealTest) :
    magnetic ((z a).val • S a (σ ∘ axisReflection d 0)) (γ.orbitProbe g) =
      magnetic ((z a).val • S a σ)
        (((CubicLabel.coordinate d).orbitLabelEquiv γ).orbitProbe g) := by
  have hi : Function.Involutive (axisReflection d 0) := by
    intro x
    funext j
    by_cases hj : j = d <;> simp [axisReflection,hj]
  let e : Site ≃ Site := ⟨axisReflection d 0,axisReflection d 0,hi,hi⟩
  refine (hasSum_magnetic hS z a _ _).unique (e.hasSum_iff.mpr (hasSum_magnetic hS z a σ _)
    |>.congr_fun ?_)
  intro x
  have he : ((CubicLabel.coordinate d).orbitLabelEquiv γ).pointEquiv
      (latticePoint a.val (e x)) = γ.pointEquiv (latticePoint a.val x) := by
    change ((CubicLabel.coordinate d).precompose γ).pointEquiv
      (latticePoint a.val (axisReflection d 0 x)) = _
    rw [CubicLabel.pointEquiv_precompose,reflected_point]
  simp only [Function.comp_apply,CubicLabel.orbitProbe_apply,he]
  rfl

private theorem reflected_sample (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) (d : Fin 3) (σ : SpinConfiguration 2) (γ : Cubic) :
    sample hS z a (seed.rotate γ) (σ ∘ axisReflection d 0) =
      sample hS z a (seed.rotate ((CubicLabel.coordinate d).orbitLabelEquiv γ)) σ := by
  simp only [sample,ContinuousMap.coe_mk,Dipole.read,Dipole.rotate,
    reflected_magnetic hS z a d σ γ]

theorem window_reflect (ν : Bond.State) (hS : IsRawField S) (f : RealTest)
    (hs : 0 < s) (d : Fin 3) (σ : SpinConfiguration 2) :
    Orbit.window ν hS f hs (σ ∘ axisReflection d 0) = Orbit.window ν hS f hs σ := by
  rw [Orbit.window_eq]
  simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,Infrared.center,
    ContinuousMap.sub_apply,ContinuousMap.const_apply,Finset.sum_sub_distrib,reflected_sample]
  rw [Equiv.sum_comp (CubicLabel.coordinate d).orbitLabelEquiv
    (fun γ => sample hS (probeUnit ν S f) (reciprocal s hs) (seed.rotate γ) σ)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
