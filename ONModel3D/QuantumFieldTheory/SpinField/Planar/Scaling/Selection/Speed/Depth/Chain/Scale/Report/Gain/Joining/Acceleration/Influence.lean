module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Region

/-! One complete simultaneous update uses at most three
spatial steps and one additional layer. The estimate is
independent of the order of the local jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}

variable {x : Process P E U} {y : Process P F V}
    {l : Region P E U F V} {H J : ℕ}
    {X : P → State E U} {Y : P → State F V}

namespace Locality

variable (h : Locality l H J x y)
include h

theorem activity {a j : ℕ} (hx : Nearby l a j X Y) (ha : a ≤ H) (hj : j ≤ J) {i : ℕ}
    (hi : i ≤ j) : (x.activity X i,y.activity Y i) ∈ l.high a i :=
  (l.high a i).add_mem (h.insert a ha i (hi.trans hj) (hx.low i hi)) (hx.high i hi)

theorem adjust {a j : ℕ} (hx : Nearby l (a+1) j X Y) (ha : a < H) (hj : j ≤ J) {i : ℕ}
    (hi : i ≤ j) :
    (x.feed X i,y.feed Y i) ∈ l.high a i ∧ (x.adjust X i,y.adjust Y i) ∈ l.low a i := by
  have hf : (x.feed X i,y.feed Y i) ∈ l.high a i := by
    cases i with
    | zero =>
      exact (l.high a 0).sub_mem (h.initial a ha hx.start)
        (h.menu a ha.le (l.low_mono (Nat.le_succ a) _ hx.start))
    | succ i =>
      have he := Nat.le_of_succ_le hi
      have ht := h.activity hx ha hj he
      exact (l.high a (i+1)).add_mem (h.linear a ha i (hi.trans hj) (hx.high i he))
        ((l.high a (i+1)).sub_mem (h.layer a ha i (hi.trans hj) ht)
          (h.linear a ha i (hi.trans hj) ht))
  exact ⟨hf,(l.low a i).sub_mem (l.low_mono (Nat.le_succ a) i (hx.low i hi))
    (h.read a ha.le i (hi.trans hj) hf)⟩

theorem lift {a j : ℕ} (ha : a+2 ≤ H) (hj : j ≤ J) {f g}
    (hfg : (f,g) ∈ l.low (a+2) j) :
    ((fun t => (x.curve t).lift j (f t)),fun t => (y.curve t).lift j (g t)) ∈ l.high a j := by
  cases j with
  | zero => exact h.menu a (by omega) (l.low_mono (by omega : a ≤ a+2) _ hfg)
  | succ j =>
    have hm := h.back (a+1) ha j hj hfg
    exact h.linear a (by omega) j hj (h.insert (a+1) (by omega) j (by omega) hm)

theorem update {a j : ℕ} (hx : Nearby l (a+3) (j+1) X Y) (ha : a+3 ≤ H) (hj : j+1 ≤ J) :
    Nearby l a j (x.update X) (y.update Y) := by
  have hf (i : ℕ) (hi : i ≤ j+1) := h.adjust (a := a+2) hx ha hj hi
  refine ⟨l.low_mono (by omega : a ≤ a+2) _ (hf 0 (Nat.zero_le _)).2,fun i hi => ?_,fun i hi => ?_⟩
  · have hm := h.mask i (by omega)
    have hu := l.low_mono (Nat.le_succ (a+1)) _ (hf (i+1) (by omega)).2
    cases hz : y.mask i with
    | false =>
      simp only [Process.update,Data.sweep,hm,hz,Bool.false_eq_true,not_false_eq_true,ite_eq_right]
      exact (l.low a i).zero_mem
    | true =>
      simp only [Process.update,Data.sweep,hm,hz,ite_eq_left]
      exact h.back a (by omega) i (by omega) hu
  have hu := hf i (by omega)
  exact (l.high a i).sub_mem ((l.high a i).add_mem (h.lift (a := a) (j := i) (by omega) (by omega) hu.2)
    (l.high_mono (by omega : a ≤ a+2) _ hu.1))
      (h.insert a (by omega) i (by omega)
        (l.low_mono (by omega : a ≤ a+3) i (hx.low i (by omega))))

theorem stage (n : ℕ) {a j : ℕ} (ha : a+3*n ≤ H) (hj : j+n ≤ J) :
    Nearby l a j (x.stage n) (y.stage n) := by
  induction n generalizing a j with
  | zero =>
    exact ⟨(l.low a 0).zero_mem,fun i _ => (l.low a i).zero_mem,
      fun i _ => (l.high a i).zero_mem⟩
  | succ n ih =>
    exact h.update (a := a) (j := j) (ih (by omega) (by omega)) (by omega) (by omega)

end Locality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
