module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Sign
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Support
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The inner and reference observables on the true lattice. The same
positive pair is averaged over all signed permutations. This preserves its
positive cosine expansion and gives all three coordinate reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open QuantumFieldTheory.SpinField MeasureTheory Synchronous
open Critical Critical.Interaction Planar.Scaling Thermal
open Bond (State Observable)
open Bond.Single.Outer (seed seed_windows)
open Bond.Single.Germ (sample_spread spread link_read)
open Infrared (Cubic Dipole sample)
open scoped InnerProductSpace

variable {S : LatticeFamily} {s : ℕ}

def window (ν : State) (hS : IsRawField S) (f : RealTest) (hs : 0 < s) : Observable :=
  Infrared.inner ν hS (probeUnit ν S f) (reciprocal s hs) (fun _ => 1) seed 1

variable (ν : State) (hS : IsRawField S) (f : RealTest) (hs : 0 < s)

theorem at_one (H : Dipole) : H.scale 1 = H := by
  apply Prod.ext <;> ext x <;> simp [Dipole.scale,Infrared.resize_apply _ one_pos]

theorem window_eq :
    window ν hS f hs = (48 : ℝ)⁻¹ • ∑ γ : Cubic,
      Infrared.center ν (sample hS (probeUnit ν S f) (reciprocal s hs) (seed.rotate γ)) := by
  simp only [window,Infrared.inner,at_one,mul_one]

theorem window_mean : ∫ σ, window ν hS f hs σ ∂ν.toMeasure = 0 :=
  Infrared.integral_inner ..

theorem window_local (h : 3 ≤ s) :
    DependsOn (window ν hS f hs) (box s : Set Site) := by
  have hd := Infrared.inner_depends ν hS (probeUnit ν S f) h (fun _ => 1)
    seed_windows.near (le_refl 1) (le_refl 1)
  rw [mul_one,Nat.floor_natCast] at hd
  unfold window
  exact hd.mono (Finset.coe_subset.mpr (Cut.box_subset (Nat.sub_le s 1)))

theorem window_positive : Positive (window ν hS f hs) := by
  let V (γ : Cubic) := sample hS (probeUnit ν S f) (reciprocal s hs) (seed.rotate γ)
  refine ⟨(48 : ℝ)⁻¹ • ∑ γ, V γ,.smul (by positivity)
    (IsTest.sum _ fun γ _ => Small.sample_test hS _ _ (seed_windows.inner.admissible.rotate γ)),
    (48 : ℝ)⁻¹ * (-(∑ γ, E ν (V γ))),?_⟩
  rw [window_eq]
  ext σ
  simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.add_apply,
    Infrared.center,ContinuousMap.sub_apply,ContinuousMap.const_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one,Finset.sum_sub_distrib,V,E_apply,mul_sub,mul_neg]
  exact sub_eq_add_neg _ _

theorem sample_frame (z : Spacing → Spacing) (a : Spacing) {H : Dipole} (hH : H.Admissible)
    (U : Uniqueness.Rank.Radial.Spin.Frame) (σ : SpinConfiguration 2) :
    sample hS z a H (rotate U.symm σ) = sample hS z a H σ := by
  rw [sample_spread hS z a hH]
  simp only [spread,ContinuousMap.sum_apply,ContinuousMap.smul_apply,link_read]
  refine Finset.sum_congr rfl fun i _ => congrArg (Bond.Single.Germ.price z a H i • ·) ?_
  exact U.symm.inner_map_map _ _

theorem window_scalar : Unit.Scalar (window ν hS f hs) := by
  intro U σ
  rw [window_eq]
  simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,Infrared.center,
    ContinuousMap.sub_apply,ContinuousMap.const_apply]
  refine congrArg ((48 : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun γ _ => congrArg (· - _) ?_)
  exact sample_frame hS _ _ (seed_windows.inner.admissible.rotate γ) U σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
end
