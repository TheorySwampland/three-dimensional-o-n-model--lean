module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint

/-! Finite test probabilities on pairs of records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset
open scoped Classical

variable {Ω I : Type} [Fintype Ω]

/-- A probability on pairs of complete records. It may have zero atoms. -/
structure Sample (Ω : Type) [Fintype Ω] where
  prob : Ω → Ω → ℝ
  nonneg : ∀ x z, 0 ≤ prob x z
  total : ∑ x, ∑ z, prob x z = 1

namespace Sample

variable (P : Sample Ω) {F G : Ω → Ω → ℝ}

def mean (F : Ω → Ω → ℝ) : ℝ := Reflect.Trial.payment P.prob F

def left (f : Ω → ℝ) : ℝ := P.mean (fun x _ => f x)

def right (f : Ω → ℝ) : ℝ := P.mean (fun _ z => f z)

theorem mono (h : ∀ x z, P.prob x z ≠ 0 → F x z ≤ G x z) : P.mean F ≤ P.mean G :=
  Reflect.Trial.payment_mono P.nonneg h

theorem nonnegative (h : ∀ x z, 0 ≤ F x z) : 0 ≤ P.mean F :=
  sum_nonneg fun x _ => sum_nonneg fun z _ => mul_nonneg (P.nonneg x z) (h x z)

@[simp] theorem constant (c : ℝ) : P.mean (fun _ _ => c) = c := by
  simp only [mean,Reflect.Trial.payment,← sum_mul,P.total,one_mul]

theorem add (F G : Ω → Ω → ℝ) : P.mean (fun x z => F x z + G x z) = P.mean F + P.mean G :=
  Reflect.Trial.payment_add _ _ _

theorem sub (F G : Ω → Ω → ℝ) : P.mean (fun x z => F x z - G x z) = P.mean F - P.mean G := by
  simp only [mean,Reflect.Trial.payment,mul_sub,sum_sub_distrib]

theorem scale (c : ℝ) (F : Ω → Ω → ℝ) : P.mean (fun x z => c * F x z) = c * P.mean F :=
  Reflect.Trial.payment_scale _ _ _

theorem sum (S : Finset I) (F : I → Ω → Ω → ℝ) :
    P.mean (fun x z => ∑ i ∈ S, F i x z) = ∑ i ∈ S, P.mean (F i) :=
  Reflect.Trial.payment_sum _ _ _

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
