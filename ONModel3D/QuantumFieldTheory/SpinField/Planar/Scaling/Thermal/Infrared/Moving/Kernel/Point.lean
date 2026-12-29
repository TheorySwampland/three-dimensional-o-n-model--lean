module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.PairProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

/-! Signed point readings in real component units on the realizing thermal rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel

open Critical Critical.Interaction Filter NonGaussian QFTInfra.Foundation QFTInfra.CFT
open NonGaussian.Dipole (corr)
open StatisticalMechanics.PhaseDiagram
open Stress (position magneticExtension magneticExtension_spin)
open Stress.Insertion.Radial (spin)
open Stress.Insertion.Radial.Buffer (cylinder edge mass)
open Stress.Shear.Net.Quadrature (tile position_tendsto)
open Thermal.Dose.Neutral.Fourier (product)
open Uniqueness.Rank.Radial
open Thermal.Infrared.Replica.Matching (charge)
open scoped Topology

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {Y : FieldLaw 2} {Δ : ℝ} {n : ℕ} {x : Config 2 n}

theorem plain_limit (h : Reheat.Realization S b a z Y) (hS : IsRawField S)
    (q : Fin n → Bool) (hx : Function.Injective x) :
    Tendsto (fun i => (Real.sqrt 2 * (z i).val)^n *
      corr (XY.freeState (b i)) (charge q (tile (a i) ∘ x))) atTop
      (𝓝 (∑ l : Spin.Color n, (product q l).re * Reheat.componentKernel Y n l x)) := by
  have hv : Tendsto (fun i => position (a i) ∘ tile (a i) ∘ x) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun j => position_tendsto h.fine (x j)
  refine (tendsto_finsetSum _ fun l _ =>
    (h.moving_component hS l hx hv).const_mul (product q l).re).congr fun i => ?_
  change _ = _ * NonGaussian.Bridge.Arm.readCharge (XY.freeState (b i))
    (Heat.Sign.charge q (tile (a i) ∘ x))
  rw [Heat.Sign.read_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem reading_limit (h : Reheat.Realization S b a z Y) (hS : IsRawField S)
    (q : Fin n → Bool) (hx : Function.Injective x) :
    Tendsto (fun i => (∏ j, mass Δ (x j) * (Real.sqrt 2 * (z i).val)) *
      corr (XY.freeState (b i)) (charge q (tile (a i) ∘ x))) atTop
      (𝓝 (Angular.reading (Reheat.componentKernel Y) Δ q x)) := by
  let w := ∏ j, mass Δ (x j)
  have ht := (plain_limit h hS q hx).const_mul w
  rw [Finset.mul_sum] at ht
  simp only [Angular.reading, cylinder, spin, magneticExtension_spin]
  have he (l : Spin.Color n) :
      w * ((product q l).re * Reheat.componentKernel Y n l x) =
        (product q l).re * (w * Reheat.componentKernel Y n l x) := mul_left_comm ..
  simp only [he] at ht
  refine ht.congr fun i => ?_
  rw [Finset.prod_mul_distrib, Fin.prod_const, mul_assoc]

theorem edge_limit (h : Reheat.Realization S b a z Y) (hS : IsRawField S)
    (hs : Scales Y Δ) {x y : Point 2} (hxy : x ≠ y) :
    Tendsto (fun i => (mass Δ x * (Real.sqrt 2 * (z i).val)) *
      (mass Δ y * (Real.sqrt 2 * (z i).val)) *
      twoPoint (XY.freeState (b i)) (tile (a i) y - tile (a i) x)) atTop
      (𝓝 (2 * edge Δ x y)) := by
  have ht := (Reheat.Reconstruction.pair_limit h hS hs hxy).const_mul
    (2 * mass Δ x * mass Δ y)
  rw [show 2 * mass Δ x * mass Δ y * Collision.powerKernel Δ x y =
    2 * edge Δ x y by rw [Collision.powerKernel, edge, Stress.Geometry.interaction_radius]; ring] at ht
  refine ht.congr fun i => ?_
  change _ = (mass Δ x * (Real.sqrt 2 * (z i).val)) *
    (mass Δ y * (Real.sqrt 2 * (z i).val)) *
    twoPoint (XY.freeState (b i)) (Collision.cell (a i) y - Collision.cell (a i) x)
  rw [Reheat.Reconstruction.latticePair, Threshold.twoPoint_eq, mul_mul_mul_comm
    (mass Δ x) (Real.sqrt 2 * (z i).val) (mass Δ y), ← sq, mul_pow, Real.sq_sqrt zero_le_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kernel
