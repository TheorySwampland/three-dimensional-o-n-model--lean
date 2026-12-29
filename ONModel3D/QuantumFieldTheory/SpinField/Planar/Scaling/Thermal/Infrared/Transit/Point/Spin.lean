module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lattice
import Mathlib.Tactic.FieldSimp

/-! The conformal change of scale is performed on every separated
word on the same moving rows, even after a further mesh selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision.Ring (spinUnit link factor reach)
open Harmonic.Spatial (index point unit unit_pos)
open Length.Return (Path Active Control)
open Reheat (Realization componentKernel)
open Bond (price)
open scoped Topology

namespace Grid

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {v u : ℕ → ℕ} {Δ : ℝ} {R : Spacing}

def amplitude (R : Spacing) (Δ : ℝ) : Spacing :=
  ⟨R.val ^ Δ,Real.rpow_pos_of_pos R.property _⟩

theorem spin (h : Realization S b a z Q) (hS : IsRawField S)
    (hc : Conformal (componentKernel Q) Δ) (hu : StrictMono u)
    (ht : Tendsto (fun i => (a i).val / unit (u i)) atTop (𝓝 R.val))
    (hv : Tendsto v atTop (map u atTop)) {n : ℕ} (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Function.Injective x) {y : ℕ → Fin n → Site}
    (hy : Tendsto (fun i => point (v i) ∘ y i) atTop (𝓝 x)) :
    Tendsto (fun i => spinUnit (physical u z (amplitude R Δ)) (v i)^n *
      spinMoment (N := 2) (state u b (v i)) l (y i)) atTop
      (𝓝 ((Real.sqrt 2)⁻¹ ^ n * componentKernel Q n l x)) := by
  obtain ⟨j,hj,he⟩ := lift hu hv
  let X : Config 2 n := fun i => R.val • x i
  have hi : Function.Injective X :=
    fun _ _ h => hx (smul_right_injective _ R.property.ne' h)
  have hs : Tendsto (fun i => Stress.position (a (j i)) ∘ y i) atTop (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine ((ht.comp hj).smul (tendsto_pi_nhds.mp hy k)).congr' ?_
    filter_upwards [he] with i hi
    rw [← hi]
    funext m
    change ((a (j i)).val / unit (u (j i))) * (unit (u (j i)) * (y i k m : ℝ)) = _
    rw [← mul_assoc,div_mul_cancel₀ _ (unit_pos _).ne']
    rfl
  have hw := ((subsequence h hj).moving_component hS l hi hs).const_mul
    ((R.val ^ Δ * (Real.sqrt 2)⁻¹)^n)
  have hr := (hc n l x hx).1 1 0 R.val (by simp) R.property
  simp only [Matrix.one_mulVec,add_zero] at hr
  change componentKernel Q n l X = _ at hr
  have hval : (R.val ^ Δ * (Real.sqrt 2)⁻¹)^n * componentKernel Q n l X =
      (Real.sqrt 2)⁻¹ ^ n * componentKernel Q n l x := by
    rw [hr,mul_pow,← Real.rpow_mul_natCast R.property.le,
      mul_assoc,mul_left_comm (R.val ^ _),← mul_assoc (R.val ^ _),← Real.rpow_add R.property]
    rw [show Δ * (n : ℝ) + -(n : ℝ) * Δ = 0 by ring, Real.rpow_zero,one_mul]
  rw [hval] at hw
  refine hw.congr' ?_
  filter_upwards [he] with i hi
  rw [← hi,row hu,multiplier hu]
  simp only [Function.comp_apply,amplitude,← mul_assoc,← mul_pow]
  have hr₂ := Real.sqrt_pos.mpr zero_lt_two
  field_simp

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
