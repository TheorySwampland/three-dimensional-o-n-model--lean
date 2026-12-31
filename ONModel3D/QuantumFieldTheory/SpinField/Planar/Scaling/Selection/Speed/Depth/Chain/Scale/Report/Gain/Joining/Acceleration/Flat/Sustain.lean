module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Invariant

/-! In the two-sided recursion the high part cancels from
the linear correction. Only the range of the low insertion
needs to be transported by the reference operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

variable {P : AddSubgroup E} {Q : AddSubgroup U}

structure Sustains (d : Data E U) (P : AddSubgroup E) (Q : AddSubgroup U) : Prop where
  read : ∀ j, ∀ x ∈ P, d.Q j x ∈ Q
  insert : ∀ j, ∀ y ∈ Q, d.S j y ∈ P
  forward : ∀ j, ∀ y ∈ Q, d.A j (d.S j y) ∈ P
  back : ∀ j, ∀ y ∈ Q, d.R j y ∈ Q
  menu : ∀ y ∈ Q, d.J y ∈ P

namespace Sustains

variable (h : Sustains d P Q)
    (hi : ∀ y ∈ Q, init y ∈ P) (hl : ∀ j, ∀ x ∈ P, step j x ∈ P)
include h

theorem field (hx : Fits P Q x) (j : ℕ) : d.field x j ∈ P :=
  P.add_mem (h.insert j _ (hx.low j)) (hx.high j)

include hi hl

theorem sweep (hx : Fits P Q x) (mask : ℕ → Bool) :
    Fits P Q (d.sweep init step mask x) := by
  have hf (j : ℕ) : d.feed init step x j ∈ P := by
    cases j with
    | zero => exact P.sub_mem (hi _ hx.start) (h.menu _ hx.start)
    | succ j =>
      have he : d.feed init step x (j+1) = step j (d.field x j) - d.A j (d.S j (x.low j)) := by
        rw [Data.feed,Data.field,map_add,sub_add_eq_sub_sub,add_sub_cancel]
      rw [he]
      exact P.sub_mem (hl j _ (h.field hx j)) (h.forward j _ (hx.low j))
  have ha (j : ℕ) : d.adjust init step x j ∈ Q :=
    Q.sub_mem (hx.low j) (h.read j _ (hf j))
  have hb (j : ℕ) : d.lift j (d.adjust init step x j) ∈ P := by
    cases j with
    | zero => exact h.menu _ (ha 0)
    | succ j => exact h.forward j _ (h.back j _ (ha (j+1)))
  refine ⟨ha 0,fun j => ?_,fun j => P.sub_mem (P.add_mem (hb j) (hf j)) (h.insert j _ (hx.low j))⟩
  simp only [Data.sweep]
  split
  · exact h.back j _ (ha (j+1))
  exact Q.zero_mem

theorem iter (mask : ℕ → Bool) (n : ℕ) : Fits P Q (d.iter init step mask n) := by
  induction n with
  | zero => exact ⟨Q.zero_mem,fun _ => Q.zero_mem,fun _ => P.zero_mem⟩
  | succ n ih => exact h.sweep hi hl ih mask

end Sustains


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
