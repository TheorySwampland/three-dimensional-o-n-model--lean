module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridColumn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local

/-! Magnetic entries of a trial layer. The two extra legs are held
in the same normalization as the unmarked expectation. For separated
tables the two angular orientations converge on the original moving
sequence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge readCharge_inv freeState_dipole)
open Stress (position)
open Reheat (kernel)
open scoped Topology

variable {n : ℕ} {ν : State} {S : LatticeFamily} {p : RealTest} {P : FieldLaw 2}
    {a : ℕ → Spacing} {β : ℕ → ℝ} {x : ℕ → Fin (n+2) → Site} {y : Config 2 (n+2)}

theorem product_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (s : Fin n → Bool) (hi : Function.Injective y)
    (hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 y)) :
    Tendsto (fun i => (probeUnit ν S p (a i)).val ^ (n+2) *
      Angle.pair (readCharge (freeState (β i))) (Kernel.word (x i 0,x i 1))
        (charge s (tail (x i)))) atTop (𝓝 (product P s y)) := by
  have h₁ := moving hν hS hp ha hb h (append true s) hi hx
  have h₂ := moving hν hS hp ha hb h (append false s) hi hx
  refine ((h₁.add h₂).div_const 2).congr fun i => ?_
  rw [charge_positive,charge_negative,← readCharge_inv _
    (charge s (tail (x i)) / Kernel.word _),inv_div,Angle.pair,← mul_add, mul_div_assoc]

theorem denominator_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hi : Function.Injective y)
    (hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 y)) :
    Tendsto (fun i => (probeUnit ν S p (a i)).val ^ 2 *
      readCharge (freeState (β i)) (Kernel.word (x i 0,x i 1))) atTop
      (𝓝 (kernel P (y 0 - y 1))) := by
  have he : Tendsto (fun i => position (a i) (x i 0 - x i 1)) atTop (𝓝 (y 0 - y 1)) := by
    refine ((tendsto_pi_nhds.mp hx 0).sub (tendsto_pi_nhds.mp hx 1)).congr fun i => ?_
    funext j
    simp only [position,Function.comp_apply,Pi.sub_apply,Int.cast_sub,mul_sub]
  refine (Reheat.tendsto_kernel hν hS hp ha hb h (sub_ne_zero.mpr (head_ne hi)) he).congr' ?_
  filter_upwards [hb] with i hi'
  rw [← readCharge_inv,Kernel.word,inv_div,freeState_dipole hi'.1.le]

theorem quotient_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (s : Fin n → Bool) (hi : Function.Injective y)
    (hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 y))
    (hk : kernel P (y 0 - y 1) ≠ 0) :
    Tendsto (fun i => (probeUnit ν S p (a i)).val ^ n *
      (Angle.pair (readCharge (freeState (β i))) (Kernel.word (x i 0,x i 1))
        (charge s (tail (x i))) / readCharge (freeState (β i)) (Kernel.word (x i 0,x i 1))))
      atTop (𝓝 (product P s y / kernel P (y 0 - y 1))) := by
  refine ((product_moving hν hS hp ha hb h s hi hx).div
    (denominator_moving hν hS hp ha hb h hi hx) hk).congr fun i => ?_
  simp only [Pi.div_apply]
  rw [pow_add,mul_assoc,mul_div_assoc,mul_div_mul_left _ _
    (sq_pos_of_pos (probeUnit ν S p (a i)).property).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
