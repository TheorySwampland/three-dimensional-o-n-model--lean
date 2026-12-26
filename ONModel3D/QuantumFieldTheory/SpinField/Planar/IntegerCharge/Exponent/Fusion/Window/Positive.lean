module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Entry

/-! Lift each coefficient to all nodes of its window. The disjoint
union retains both occurrences of a node shared by two windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Scaling.Collision NonGaussian
open Estimate (Pair)

theorem avg_psd {A : Pair → Pair → ℝ} (k : ℕ) (hA : Gram.PSD A) :
    Gram.PSD (fun W V : Plan => avg k W V A) := by
  intro J _ W c
  have h := hA (Σ i : J, ↥(W i).nodes) (fun a => place k a.2.val)
    (fun a => c a.1 * (W a.1).w a.2.val)
  simp only [Fintype.sum_sigma] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [avg, Finset.mul_sum]
  rw [← Finset.sum_coe_sort (W i).nodes]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_coe_sort (W j).nodes]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm (c i) _ (c j), mul_assoc (c i * c j)]

theorem psd {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P Q : Pair) : Gram.PSD (form ν z k P Q) :=
  avg_psd k (Gram.psd_read hν z k P Q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
