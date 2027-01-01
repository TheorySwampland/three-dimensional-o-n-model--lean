module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Passage

/-! Track different closed support groups at each height up to the actual stop. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Acceleration
open scoped Topology
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ}
    {d : Data E W} {init : W → E} {step : ℕ → E → E}
    {P : ℕ → AddSubgroup E} {Q : ℕ → AddSubgroup W} {x : State E W}

structure Moving (d : Data E W) (N : ℕ)
    (P : ℕ → AddSubgroup E) (Q : ℕ → AddSubgroup W) : Prop where
  read : ∀ j ≤ N, ∀ x ∈ P j, d.Q j x ∈ Q j
  insert : ∀ j ≤ N, ∀ y ∈ Q j, d.S j y ∈ P j
  forward : ∀ j < N, ∀ y ∈ Q j, d.A j (d.S j y) ∈ P (j+1)
  back : ∀ j < N, ∀ y ∈ Q (j+1), d.R j y ∈ Q j
  menu : ∀ y ∈ Q 0, d.J y ∈ P 0

structure Within (N : ℕ) (P : ℕ → AddSubgroup E) (Q : ℕ → AddSubgroup W)
    (x : State E W) : Prop where
  start : x.v ∈ Q 0
  low : ∀ j ≤ N, x.low j ∈ Q j
  high : ∀ j ≤ N, x.high j ∈ P j

namespace Moving

variable (h : Moving d N P Q)
    (hi : ∀ y ∈ Q 0, init y ∈ P 0)
    (hl : ∀ j < N, ∀ x ∈ P j, step j x ∈ P (j+1))
include h

theorem field (hx : Within N P Q x) (j : ℕ) (hj : j ≤ N) : d.field x j ∈ P j :=
  (P j).add_mem (h.insert j hj _ (hx.low j hj)) (hx.high j hj)

include hi hl

theorem sweep (hx : Within N P Q x) :
    Within N P Q (d.sweep init step (stop N) x) := by
  have hf (j : ℕ) (hj : j ≤ N) : d.feed init step x j ∈ P j := by
    cases j with
    | zero => exact (P 0).sub_mem (hi _ hx.start) (h.menu _ hx.start)
    | succ j =>
      have he : d.feed init step x (j+1) = step j (d.field x j) - d.A j (d.S j (x.low j)) := by
        rw [Data.feed,Data.field,map_add,sub_add_eq_sub_sub,add_sub_cancel]
      rw [he]
      exact (P _).sub_mem (hl j hj _ (h.field hx j (by omega)))
        (h.forward j hj _ (hx.low j (by omega)))
  have ha (j : ℕ) (hj : j ≤ N) : d.adjust init step x j ∈ Q j :=
    (Q _).sub_mem (hx.low j hj) (h.read j hj _ (hf j hj))
  have hb (j : ℕ) (hj : j ≤ N) : d.lift j (d.adjust init step x j) ∈ P j := by
    cases j with
    | zero => exact h.menu _ (ha 0 hj)
    | succ j => exact h.forward j hj _ (h.back j hj _ (ha (j+1) hj))
  refine ⟨ha 0 (Nat.zero_le N),fun j _ => ?_,fun j hj =>
    (P j).sub_mem ((P j).add_mem (hb j hj) (hf j hj)) (h.insert j hj _ (hx.low j hj))⟩
  simp only [Data.sweep,stop,decide_eq_true_eq]
  split
  · rename_i hj
    exact h.back j hj _ (ha (j+1) hj)
  exact (Q j).zero_mem

theorem iter (i : ℕ) : Within N P Q (d.iter init step (stop N) i) := by
  induction i with
  | zero => exact ⟨(Q 0).zero_mem,fun j _ => (Q j).zero_mem,fun j _ => (P j).zero_mem⟩
  | succ i ih => exact h.sweep hi hl ih

end Moving

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
