module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Local
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Four
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert.Gather

/-! Schur estimate for a restriction of a local kernel, deficit-mirror.md, L1.2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {o : Site} {d : ℕ} {b : ℝ} {H : Site → Site → ℝ}

/-- Any rectangular restriction has the same bound, including cells cut by a window. -/
theorem Local.op_bound (h : Local o d b H) (S T : Finset Site) :
    Table.Partition.Bound (fun x : ↥S => fun y : ↥T => H x y) (1 + b) := by
  have hb := add_nonneg zero_le_one h.nonneg
  refine Table.Partition.bound_iff_top.2 ⟨hb, ?_⟩
  refine (Ladder.Insert.top_schur hb hb (fun x => ?_) fun y => ?_).trans_eq
    (Real.sqrt_mul_self hb)
  · exact (sum_coe_sort T (fun y => |H x y|)).trans_le (h.row_le x T)
  · exact (sum_coe_sort S (fun x => |H x y|)).trans_le (h.col_le y S)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
