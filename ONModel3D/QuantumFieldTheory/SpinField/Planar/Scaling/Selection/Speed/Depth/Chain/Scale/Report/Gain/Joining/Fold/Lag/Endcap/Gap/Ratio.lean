module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Shrink only the radius at which the output is priced. The adjustment has constant term one, even though the formal row was clipped at the original radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Finset WordJet PowerSeries TreeJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {R : Kernel Ω I} {T : Kernel Ω J}
    {r δ θ : ℝ} {k : ℕ}

theorem ratio (hr : 0 ≤ r) (ht : 0 ≤ θ) (hu : θ ≤ 1) (hd : 0 ≤ δ) (hu' : δ ≤ 1/2)
    (o : J) (i : I) :
    testNorm k (θ*r) (Q.adjustment T R k r δ o i - 1) ≤ 3*θ := by
  have hz : coeff 0 (Q.adjustment T R k r δ o i) = 1 :=
    Wedge.ratio_zero (Q.density_zero _) (Q.density_zero _) _ _ _
  refine (Thread.shrink_between (mul_nonneg ht hr) hr ht hu le_rfl hz).trans ?_
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left (ratio_bound hd hu' (Q.density_zero _)) ht

theorem change (hr : 0 ≤ r) (ht : 0 ≤ θ) (hu : θ ≤ 1) (hd : 0 ≤ δ) (hu' : δ ≤ 1/2)
    (f : I → Direction) (o : J) :
    testNorm k (θ*r) (Q.predict T R k r δ f o - Q.plain T R f o) ≤
      3*θ * Q.average T R (fun i => testNorm k (θ*r) (f i)) o := by
  rw [Model.predict,Model.plain,← sum_sub_distrib,Model.average,mul_sum]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
  let c := Q.conditional T R o i
  let v := Q.adjustment T R k r δ o i
  have hv : testNorm k (θ*r) (v-1) ≤ 3*θ := ratio hr ht hu hd hu' o i
  rw [show C c*v*f i-C c*f i = C c*((v-1)*f i) by ring]
  refine (scaled ..).trans ?_
  rw [abs_of_nonneg (Q.conditional_nonneg ..),mul_left_comm (3*θ)]
  exact mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right hv (apply_nonneg ..))) (Q.conditional_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
