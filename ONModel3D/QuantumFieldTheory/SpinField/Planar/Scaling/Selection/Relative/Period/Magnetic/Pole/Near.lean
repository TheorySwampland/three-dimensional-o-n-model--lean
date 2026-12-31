module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Channel

/-! For the elimination recurrence, a term that vanishes at infinity can be discarded before taking any fixed finite difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]

def Near (x y : ℕ → H) : Prop := Tendsto (fun n => x n - y n) atTop (𝓝 0)

def delta {E : Type*} [Sub E] (p : ℕ) (x : ℕ → E) (n : ℕ) := x (n+p) - x n

variable {x y z : ℕ → H}

theorem Near.symm (h : Near x y) : Near y x := by
  unfold Near at *
  simpa only [neg_sub,neg_zero] using h.neg

theorem Near.trans (h : Near x y) (g : Near y z) : Near x z := by
  unfold Near at *
  simpa only [sub_add_sub_cancel,add_zero] using h.add g

theorem Near.shift (h : Near x y) (p : ℕ) : Near (fun n => x (n+p)) (fun n => y (n+p)) :=
  Tendsto.comp h (tendsto_add_atTop_nat p)

theorem Near.sub (h : Near x y) {u v : ℕ → H} (g : Near u v) :
    Near (fun n => x n - u n) (fun n => y n - v n) := by
  unfold Near at *
  have hh := h.sub g
  rw [sub_zero] at hh
  exact hh.congr fun n => sub_sub_sub_comm (x n) (y n) (u n) (v n)

theorem Near.delta (h : Near x y) (p : ℕ) : Near (delta p x) (delta p y) :=
  (h.shift p).sub h

theorem Near.map [NormedSpace ℝ H] [NormedSpace ℝ K] (h : Near x y) (f : H →L[ℝ] K) :
    Near (fun n => f (x n)) (fun n => f (y n)) := by
  unfold Near at h ⊢
  have hh := (f.continuous.tendsto _).comp h
  simpa only [Function.comp_def,map_zero,map_sub] using hh

theorem Near.limit (h : Near x y) {a : H} (g : Tendsto y atTop (𝓝 a)) : Tendsto x atTop (𝓝 a) := by
  unfold Near at h
  simpa only [sub_add_cancel,zero_add] using h.add g

theorem Near.periodic {p : ℕ} (h : Near x y) (hp : p ≠ 0)
    (hx : ∀ n, x (n+p) = x n) (hy : ∀ n, y (n+p) = y n) (i : ℕ) : x i = y i := by
  have ht : Tendsto (fun k : ℕ => i+k*p) atTop atTop :=
    tendsto_atTop_mono (fun k => show id k ≤ i+k*p from
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp)).trans (Nat.le_add_left _ _)) tendsto_id
  have he (k : ℕ) : x (i+k*p) - y (i+k*p) = x i - y i := by
    induction k with
    | zero => rw [zero_mul,add_zero]
    | succ k ih => rw [Nat.succ_mul,← add_assoc,hx,hy,ih]
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique tendsto_const_nhds ((Tendsto.comp h ht).congr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
