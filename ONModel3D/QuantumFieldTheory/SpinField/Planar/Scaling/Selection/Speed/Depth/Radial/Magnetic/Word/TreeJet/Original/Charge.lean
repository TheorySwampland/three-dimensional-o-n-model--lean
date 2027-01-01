module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the physical and finite-cylinder charges, including the
product of observations on disjoint sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

namespace Kernel

open Reference Meet.Reading
variable [MeasurableSpace A] [MeasurableSingletonClass A] (M : Model (↥S → A))
    (hm : ∀ x, M.base x = entries ((reader P).draw ν) S x)

include hm

theorem obs_charge (i : I) : (∫ σ, Y.obs P i σ ∂ν.toMeasure) = M.charge Y i := by
  rw [obs_integral]
  simp only [Meet.Mixing.mean,Model.charge,Model.mass,hm]

theorem value_mass (f : I → ℝ) : (∫ σ, Y.value P f σ ∂ν.toMeasure) =
    M.mass (fun x => ∑ i, Y.prob x i * f i) := by
  rw [value_integral]
  simp only [Meet.Mixing.mean,Model.mass,hm]

variable {Y} {V : Kernel (↥S → A) J}

theorem joint_mass (h : Y.Uses D) (g : V.Uses E) (hd : Disjoint D E)
    (f : I → ℝ) (v : J → ℝ) :
    (∫ σ, Y.value P f σ * V.value P v σ ∂ν.toMeasure) =
      M.mass (fun x => (∑ i, Y.prob x i * f i) * ∑ l, V.prob x l * v l) := by
  rw [← show (Y.join V).value P (fun z => f z.1 * v z.2) =
    fun σ => Y.value P f σ * V.value P v σ from value_join P h g hd f v,value_mass _ P M hm]
  refine congrArg M.mass (funext fun x => ?_)
  simp only [join,Fintype.sum_prod_type]
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
