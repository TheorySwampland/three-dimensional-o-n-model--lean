module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Partition
import Mathlib.Tactic.Ring

/-! Factor the mark average before combining independent components.
A single random orientation for an entire layer would not give this
factorization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


def weighted (D : Finset (Finset Site)) (f : Mark D → ℝ) :=
  ∑ a, price D * f a

theorem weighted_const (h : Packet H D) (x : ℝ) : weighted D (fun _ => x) = x := by
  rw [weighted,← sum_mul,price_total h,one_mul]

theorem weighted_mul (h : Disjoint D E) (f : Mark D → ℝ) (g : Mark E → ℝ) :
    weighted (D ∪ E) (fun c =>
      f (restrict subset_union_left c) * g (restrict subset_union_right c)) =
      weighted D f * weighted E g := by
  let j (p : Mark D × Mark E) := (price D * f p.1) * (price E * g p.2)
  calc
    _ = ∑ p, j p := by
      refine Fintype.sum_equiv (partition h) _ _ fun c => ?_
      change price (D ∪ E) *
        (f (restrict subset_union_left c) * g (restrict subset_union_right c)) =
        price D * f (restrict subset_union_left c) *
          (price E * g (restrict subset_union_right c))
      rw [price_union h]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rw [weighted,weighted,sum_mul]
      exact sum_congr rfl fun _ _ => by rw [mul_sum]

theorem weighted_restrict (h : D ⊆ E) (hp : Packet H E) (f : Mark D → ℝ) :
    weighted E (fun a => f (restrict h a)) = weighted D f := by
  obtain ⟨Z,hz,rfl⟩ : ∃ Z, Disjoint D Z ∧ E = D ∪ Z :=
    ⟨E \ D,disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha,
      (union_sdiff_of_subset h).symm⟩
  have hx := weighted_mul hz f (fun _ => 1)
  rw [weighted_const (hp.mono subset_union_right),mul_one] at hx
  simpa only [mul_one] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
