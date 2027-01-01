module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Direct payments for the raw response, its normalization and the final response in the original diagram coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

open Motor (heavy loud plain standard facing shelter)

variable {o : F.Tables} {r₀ : ℕ} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

namespace Ample

variable (h : Ample F N K) (M₀ : Motor F N r₀ o)
include h

theorem raw (p : Hulled × Fin r₀) :
    Weight.Pays M₀.bulk.weight (heavy F r₀) (fun _ => 1) K p ∧
    Weight.Pays M₀.touches.weight (heavy F r₀) (fun _ => 1) K p ∧
    Weight.Pays M₀.away.weight (heavy F r₀) (fun _ => 1) K p := by
  have hu : |(1:ℝ)| ≤ K := abs_one.trans_le h.bounds.one
  refine ⟨(h.drop p.1.1 p.1.2 (show |(1:ℝ)| ≤ 1 by norm_num)).grow (size_pos _ _).le,
    same_weight (heavy F r₀) (m := fun _ => 1) (p := p) hu,?_⟩
  change |(1:ℝ)| * (F.hulledRow r₀).amp p *
      exp (max 0 ((F.hulledRow r₀).size p - (F.hulledRow r₀).size p)) ≤
    K * ((F.hulledRow r₀).amp p * expense F.ratio.val p.1.1.2)
  rw [sub_self,max_self,Real.exp_zero,mul_one,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hu ((F.hulledRow r₀).pos p).le).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h.bounds.one)
      ((F.hulledRow r₀).pos p).le) (expense_nonneg _ _))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem drift (p : Hulled × Fin r₀) :
    Weight.Pays (F.diagram.pull (fun x : Hulled × Fin r₀ => x.1.1)
      (measurable_fst.comp measurable_fst)) (heavy F r₀)
      (fun x => -(pointCount x.1.1 : ℝ)) K p :=
  h.correction p.1.1 p.1.2 (c := -(pointCount p.1.1:ℝ)) (by
    rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact point_expense _ _)

theorem response (hf : Fit F) (hw : w.1 ≠ 0) (i : Fin r₀) :
    Weight.Pays (M₀.answer.weight.pull
      (fun p : Family × Fin r₀ => ((p.1,Motor.shelter F N p.1),p.2))
      ((measurable_fst.prodMk (Motor.measurable_shelter.comp measurable_fst)).prodMk measurable_snd))
        (loud F r₀) (fun _ => 1) K (w,i) ∧
    Weight.Pays M₀.edges.weight (loud F r₀) (fun _ => 1) K (w,i) :=
  ⟨(h.shelter hf hw).grow (size_pos F.ratio.val w).le,
    same_weight (loud F r₀) (m := fun _ => 1) (p := (w,i)) (abs_one.trans_le h.bounds.one)⟩

omit h [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem heavy_price {p : Hulled} (hK : heavyCost F p ≤ K) (i : Fin r₀)
    (hc : |c| ≤ 1) :
    |c| * (heavy F r₀).amp (p,i) * exp (max 0 ((heavy F r₀).size (p,i) - 0)) ≤ K * 1 := by
  rw [sub_zero,mul_one]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left ((heavy F r₀).pos (p,i)).le hc) (Real.exp_pos _).le).trans hK

theorem standard_price (i : Fin r₀) :
    |(1/2:ℝ)| * M₀.raw.weight.amp (standard F N,i) *
      exp (max 0 (M₀.raw.weight.size (standard F N,i) - 0)) ≤ K * 1 :=
  heavy_price h.bounds.standard i (by norm_num)

theorem facing_price (a : Fin F.ends.count × Fin F.ends.count) (i : Fin r₀) :
    |(1:ℝ)| * M₀.answer.weight.amp (facing F N a,i) *
      exp (max 0 (M₀.answer.weight.size (facing F N a,i) - 0)) ≤ K * 1 :=
  heavy_price (h.bounds.facing a) i (by norm_num)

end Ample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
