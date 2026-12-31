module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Family

/-! Real or symmetry-invariant subspaces can be checked one
primitive at a time, before passing to a terminal or infinite
trajectory. -/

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

structure Preserves (d : Data E U) (init : U → E) (step : ℕ → E → E)
    (P : AddSubgroup E) (Q : AddSubgroup U) : Prop where
  read : ∀ j, ∀ x ∈ P, d.Q j x ∈ Q
  insert : ∀ j, ∀ y ∈ Q, d.S j y ∈ P
  linear : ∀ j, ∀ x ∈ P, d.A j x ∈ P
  back : ∀ j, ∀ y ∈ Q, d.R j y ∈ Q
  menu : ∀ y ∈ Q, d.J y ∈ P
  initial : ∀ y ∈ Q, init y ∈ P
  layer : ∀ j, ∀ x ∈ P, step j x ∈ P

structure Fits (P : AddSubgroup E) (Q : AddSubgroup U) (x : State E U) : Prop where
  start : x.v ∈ Q
  low : ∀ j, x.low j ∈ Q
  high : ∀ j, x.high j ∈ P

namespace Preserves

variable (h : Preserves d init step P Q)
include h

theorem field (hx : Fits P Q x) (j : ℕ) : d.field x j ∈ P :=
  P.add_mem (h.insert j _ (hx.low j)) (hx.high j)

theorem sweep (hx : Fits P Q x) (mask : ℕ → Bool) :
    Fits P Q (d.sweep init step mask x) := by
  have hf (j : ℕ) : d.feed init step x j ∈ P := by
    cases j with
    | zero => exact P.sub_mem (h.initial _ hx.start) (h.menu _ hx.start)
    | succ j =>
      exact P.add_mem (h.linear j _ (hx.high j))
        (P.sub_mem (h.layer j _ (h.field hx j)) (h.linear j _ (h.field hx j)))
  have ha (j : ℕ) : d.adjust init step x j ∈ Q :=
    Q.sub_mem (hx.low j) (h.read j _ (hf j))
  have hl (j : ℕ) : d.lift j (d.adjust init step x j) ∈ P := by
    cases j with
    | zero => exact h.menu _ (ha 0)
    | succ j =>
      exact h.linear j _ (h.insert j _ (h.back j _ (ha (j+1))))
  refine ⟨ha 0,fun j => ?_,fun j => P.sub_mem (P.add_mem (hl j) (hf j)) (h.insert j _ (hx.low j))⟩
  simp only [Data.sweep]
  split
  · exact h.back j _ (ha (j+1))
  exact Q.zero_mem

theorem iter (mask : ℕ → Bool) (n : ℕ) : Fits P Q (d.iter init step mask n) := by
  induction n with
  | zero => exact ⟨Q.zero_mem,fun _ => Q.zero_mem,fun _ => P.zero_mem⟩
  | succ n ih => exact h.sweep ih mask

end Preserves

section Complex

variable [NormedSpace ℂ E] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {L s : ℝ} (f : Family M C b D γ L s r curve start advance)
    {t : ℂ} (ht : t ∈ Metric.ball (0:ℂ) s)
    (hp : Preserves (curve t) (start t) (advance t) P Q)
include ht hp

theorem Family.v_mem (hQ : IsClosed (Q : Set U)) (m : ℕ → Bool) : f.v m t ∈ Q :=
  hQ.mem_of_tendsto ((f.patch.tilt_uniform (f.solves m)).tendsto_at ht)
    (.of_forall fun n => (hp.iter m n).start)

theorem Family.B_mem (hP : IsClosed (P : Set E)) (m : ℕ → Bool) (j : ℕ) : f.B m t j ∈ P :=
  hP.mem_of_tendsto ((f.patch.field_uniform (f.solves m) j).tendsto_at ht)
    (.of_forall fun n => hp.field (hp.iter m n) j)

end Complex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
