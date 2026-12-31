module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Difference
import Mathlib.Tactic.Abel

/-! Linear ingredients of the two nonlinear sources. In particular,
centering a family of output layers uses its fixed output law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset MeasureTheory Reference
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord)
open Chain.Scale.Report.Gain.Carrier.Spin (wordMean word_function_integrable)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open Meet.Coefficient (Operator)
open Reverse (Row lift Test)
open scoped Classical

variable {A : Type} {m s : ℕ}

def extensive (A : Type) (n : ℕ) : Layers A →ₗ[ℝ] Test A n where
  toFun H := energy H n
  map_add' H G := by
    funext x
    simp only [energy,Pi.add_apply,sum_add_distrib]
  map_smul' c H := by
    funext x
    simp only [energy,Pi.smul_apply,RingHom.id_apply,smul_sum]

def centralMap (A : Type) (m s : ℕ) : Layers A →ₗ[ℝ] Test A (combine s m) where
  toFun := central m s
  map_add' H G := by
    funext x
    simp only [central,partialWord,Pi.add_apply,sum_add_distrib]
  map_smul' c H := by
    funext x
    simp only [central,partialWord,Pi.smul_apply,RingHom.id_apply,smul_sum]

def compose (A : Type) (s : ℕ) : Row A s →ₗ[ℝ] Module.End ℝ (Test A s) →ₗ[ℝ] Row A s where
  toFun F := {
    toFun R := F.comp R
    map_add' R S := LinearMap.ext fun x => F.map_add (R x) (S x)
    map_smul' c R := LinearMap.ext fun x => F.map_smul c (R x) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype A]

def restrict (A : Type) [Fintype A] (m s : ℕ) :
    Operator (Word A (combine s m)) (Word A s) →ₗ[ℝ] Module.End ℝ (Test A s) where
  toFun L := L.toLinearMap.comp (lift (le_combine s m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def applyTo (A : Type) [Fintype A] (m s : ℕ) :
    Test A (combine s m) →ₗ[ℝ] Operator (Word A (combine s m)) (Word A s) →ₗ[ℝ] Test A s where
  toFun f := {
    toFun L := L f
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_add' f g := LinearMap.ext fun L => L.map_add f g
  map_smul' c f := LinearMap.ext fun L => L.map_smul c f

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def center (z : Letters A) : Module.End ℝ (Layers A) where
  toFun := zeroMean z
  map_add' H G := by
    funext j x
    simp only [zeroMean,wordMean,Pi.add_apply]
    rw [integral_add (word_function_integrable z (H j)) (word_function_integrable z (G j))]
    abel
  map_smul' c H := by
    funext j x
    simp only [zeroMean,wordMean,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [integral_const_mul,mul_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
