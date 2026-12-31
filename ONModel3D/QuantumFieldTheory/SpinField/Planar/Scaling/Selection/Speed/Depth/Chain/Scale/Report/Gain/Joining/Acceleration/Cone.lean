module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Result

/-! One simultaneous update reads no level farther than one
above its own. The data at larger levels, including any terminal
condition there, do not affect an iterate inside this cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

variable {d' : Data E U} {init' : U → E} {step' : ℕ → E → E} {mask' : ℕ → Bool}
    {m n : ℕ}

def stop (m : ℕ) (j : ℕ) : Bool := decide (j < m)

structure Same (m : ℕ) (x y : State E U) : Prop where
  start : x.v = y.v
  low : ∀ j ≤ m, x.low j = y.low j
  high : ∀ j ≤ m, x.high j = y.high j

structure Match (m : ℕ) (d d' : Data E U) (init init' : U → E)
    (step step' : ℕ → E → E) (mask mask' : ℕ → Bool) : Prop where
  begin_eq : init = init'
  start : d.J = d'.J
  read : ∀ j ≤ m, d.Q j = d'.Q j
  insert : ∀ j ≤ m, d.S j = d'.S j
  back : ∀ j < m, d.R j = d'.R j
  linear : ∀ j < m, d.A j = d'.A j
  layer : ∀ j < m, step j = step' j
  switch : ∀ j < m, mask j = mask' j

namespace Match

theorem stop_full (d : Data E U) (init : U → E) (step : ℕ → E → E) (m : ℕ) :
    Match m d d init init step step (stop m) full :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun j hj => by simp only [stop,hj,decide_true,full]⟩

variable (h : Match m d d' init init' step step' mask mask')
include h

theorem field (hx : Same n x y) (hn : n ≤ m) {j : ℕ} (hj : j ≤ n) :
    d.field x j = d'.field y j := by
  rw [Data.field,Data.field,h.insert j (hj.trans hn),hx.low j hj,hx.high j hj]

theorem sweep (hx : Same (n+1) x y) (hn : n+1 ≤ m) :
    Same n (d.sweep init step mask x) (d'.sweep init' step' mask' y) := by
  have hf (j : ℕ) (hj : j ≤ n+1) : d.feed init step x j = d'.feed init' step' y j := by
    cases j with
    | zero => rw [Data.feed,Data.feed,h.start,h.begin_eq,hx.start]
    | succ j =>
      have hm := hj.trans hn
      have hj' : j ≤ n+1 := (Nat.le_succ _).trans hj
      rw [Data.feed,Data.feed,h.linear j hm,h.layer j hm,hx.high j hj',h.field hx hn hj']
  have ha (j : ℕ) (hj : j ≤ n+1) : d.adjust init step x j = d'.adjust init' step' y j := by
    rw [Data.adjust,Data.adjust,hx.low j hj,h.read j (hj.trans hn),hf j hj]
  have hl (j : ℕ) (hj : j ≤ n) : d.lift j = d'.lift j := by
    cases j with
    | zero => exact h.start
    | succ j =>
      have hm := hj.trans (Nat.le_of_succ_le hn)
      rw [Data.lift,Data.lift,h.linear j hm,h.back j hm,h.insert j (Nat.le_of_lt hm)]
  refine ⟨ha 0 (Nat.zero_le _),fun j hj => ?_,fun j hj => ?_⟩
  · have hm := (Nat.succ_le_succ hj).trans hn
    simp only [Data.sweep,h.switch j hm,h.back j hm,ha (j+1) (Nat.succ_le_succ hj)]
  have hj' := hj.trans (Nat.le_succ n)
  simp only [Data.sweep,hl j hj,ha j hj',hf j hj',h.insert j (hj'.trans hn),hx.low j hj']

theorem iter (k : ℕ) (hk : n+k ≤ m) :
    Same n (d.iter init step mask k) (d'.iter init' step' mask' k) := by
  induction k generalizing n with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih => exact h.sweep (ih (by omega)) (by omega)

end Match

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
