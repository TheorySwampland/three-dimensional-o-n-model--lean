module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a long ring step all terms containing a positive-order correction are paid by a lower-order antisymmetric product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

omit [Fintype J] in
theorem expand (F : J → I → Direction) (f g : I → Direction) (x y : J) :
    wedge (fun x => ∑ i, F x i * f i) (fun x => ∑ i, F x i * g i) x y =
      ∑ i, ∑ j, F x i * F y j * wedge f g i j := by
  rw [wedge,sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [wedge]; ring

variable (Q T P)
local notation "U" => Q.predict T P k r δ
local notation "V" => Q.plain T P
local notation "A" => Q.adjustment T P k r δ
local notation "b" => Q.conditional T P

theorem difference (k : ℕ) (r δ : ℝ) (f g : I → Direction) (x y : J) :
    wedge (Q.predict T P k r δ f) (Q.predict T P k r δ g) x y -
    wedge (V f) (V g) x y =
      ∑ i, ∑ j, C (b x i*b y j) *
        ((Q.adjustment T P k r δ x i * Q.adjustment T P k r δ y j - 1)*wedge f g i j) := by
  unfold Model.predict Model.plain
  rw [expand (fun z i => C (b z i)*Q.adjustment T P k r δ z i) f g,
    expand (fun z i => C (b z i)) f g,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem single (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hn : n ≤ k) (f g : I → Direction)
    (x y : J) :
    testNorm n r (wedge (U f) (U g) x y - wedge (V f) (V g) x y) ≤
      10 * ∑ i, b x i * ∑ j, b y j * lower n r (wedge f g i j) := by
  rw [difference]
  simp only [mul_sum]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
  refine (map_sum_le_sum ..).trans (sum_le_sum fun j _ => ?_)
  have hp := Q.conditional_nonneg T P x i
  have hq := Q.conditional_nonneg T P y j
  rw [test_scale,abs_of_nonneg (mul_nonneg hp hq)]
  exact (mul_le_mul_of_nonneg_left (adjust Q T P hd hu hn x y i j _) (mul_nonneg hp hq)).trans_eq
    (by ring)

theorem transfer (ho : ∀ o, 0 < Q.charge T o) (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hn : n ≤ k) (f g : I → Direction) :
    area Q T n r (U f) (U g) ≤ area Q T n r (V f) (V g) + 10 * previous Q P n r f g := by
  unfold previous area
  rw [← through Q T P ho,← both_scale,← both_add]
  refine both_mono (Q.charge_nonneg T) fun x y => ?_
  rw [← sub_add_cancel (wedge (U f) (U g) x y) (wedge (V f) (V g) x y),add_comm (testNorm _ _ _)]
  exact (map_add_le_add ..).trans (add_le_add (single Q T P hd hu hn f g x y) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
