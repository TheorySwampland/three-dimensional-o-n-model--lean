module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array
import Mathlib.Tactic.Ring

/-! Evaluate the unchanged kernel and one menu column together.
The result is the physical tilted row before normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]


open UniqueCFT.Report (Law)
open Lift (push)

variable {W A : Type} [Fintype W] [Fintype A]
    (K : W → Law A) (p : Law A) (q : W → G) (f : W → V →L[ℝ] ℝ) (J : V →L[ℝ] G)

theorem pushed (O : G →L[ℝ] ℝ) (a : A) :
    O (push K q a) = ∑ w, (K w).mass a * O (q w) := by
  simp only [push,map_sum,map_smul,smul_eq_mul]

theorem reading (O : G →L[ℝ] ℝ) (v : V)
    (h : ∑ w, O (q w) * f w v = O (J v)) (a : A) :
    O (push K q a + column K p q f J a v) =
      ∑ w, O (q w) * (1 + f w v) * (K w).mass a := by
  rw [map_add,pushed,column_test _ _ _ _ _ _ _ h,← sum_add_distrib]
  exact sum_congr rfl fun w _ => by ring

theorem marked_read {I : Type} (s : I → Law W) (g : I → W → ℝ)
    (O : G →L[ℝ] ℝ) (i : I) (v : V)
    (hc : ∀ w, g i w = 1 + f w v)
    (h : ∑ w, O (q w) * f w v = O (J v)) (a : A) (Z : ℝ)
    (ho : ∀ w, O (q w) = Z * (s i).mass w) :
    O (push K q a + column K p q f J a v) = Z * marked s g (fun _ => K) i a := by
  rw [reading _ _ _ _ _ _ _ h,marked,mul_sum]
  exact sum_congr rfl fun w _ => by rw [ho,hc,mul_assoc,mul_assoc,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
