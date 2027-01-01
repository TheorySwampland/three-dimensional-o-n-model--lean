module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Bundle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the unperturbed template against the very same spin and private-letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier (reader)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m n b : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site}
    {r δ η M K : ℝ} {k : ℕ}
variable {U V : Set Site} {H ε : ℝ}

namespace Menu

variable (L₀ : Menu (↥S → A))

def reading (P : Sensor A 0 L) (z : Site) : Observable :=
  ∑ i, L₀.w i • (L₀.p i).shifted P z (L₀.g i)

theorem bounded : IsBoundedObservable (L₀.reading P z) :=
  IsBoundedObservable.finsetSum _
    (fun i => ((L₀.p i).shifted_bounded P z (L₀.g i)).smul _) _

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem row_eq (hν : IsFreeBoundaryState betaChi ν) (hm : Measured P ν Q)
    (hu : ∀ i, (L₀.p i).Uses U) (hv : R.Uses V) (hd : Disjoint U V)
    (f : I → ℝ) :
    L₀.row Q R f =
      ∫ σ, L₀.reading P z σ * R.shifted P z f σ ∂ν.toMeasure := by
  have hi (i : L₀.ι) (_ : i ∈ univ) : Integrable
      (fun σ => L₀.w i * ((L₀.p i).shifted P z (L₀.g i) σ * R.shifted P z f σ))
      ν.toMeasure :=
    ((((L₀.p i).shifted_bounded P z _).mul (R.shifted_bounded P z _)).integrable _).const_mul _
  simp only [row,reading,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,mean_eq _ _ hν hm z]
  refine congrArg (L₀.w i * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  exact congrFun (Kernel.value_join P (hu i) hv hd _ f) _

end Menu

namespace Menu

variable (L₀ : Menu (↥S → A))

theorem projected (Q : Model (↥S → A)) (P : Sensor A 0 L)
    (T : Kernel (↥S → A) J) (z : Site) :
    T.shifted P z (L₀.real Q T) =
      ∑ i, L₀.w i • T.shifted P z (Q.average T (L₀.p i) (L₀.g i)) := by
  funext σ
  simp only [real,Kernel.shifted,Kernel.value,Function.comp_apply,
    Finset.sum_apply,mul_sum,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm ..

variable {L₀}

theorem Bound.column (h : L₀.Bound k r ε K H)
    (hp : ∀ i, Residual Q T (L₀.p i) P z m η)
    (hm : 0 < m) (hn : m ≤ n) (he : 0 ≤ η) :
    prediction (L₀.reading P z - T.shifted P z (L₀.real Q T)) n ≤ H*(η*K) := by
  rw [reading,projected,← sum_sub_distrib]
  simp only [← smul_sub]
  have hb (i : L₀.ι) := (((L₀.p i).shifted_bounded P z (L₀.g i)).sub
    (T.shifted_bounded P z (Q.average T (L₀.p i) (L₀.g i)))).smul (L₀.w i)
  have hk := zero_le_one.trans h.cap
  refine (prediction_finsetSum_le n _ hb _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right h.total (mul_nonneg he hk)))
  rw [sum_mul]
  exact sum_le_sum fun i _ => (prediction_smul ..).trans_le
    (mul_le_mul_of_nonneg_left ((hp i).transfer hm hn _ hk (h.scalar i)) (abs_nonneg _))

end Menu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
