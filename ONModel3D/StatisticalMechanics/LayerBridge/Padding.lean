module

public import ONModel3D.StatisticalMechanics.LayerBridge.Power
public import ONModel3D.StatisticalMechanics.Lateral.Step

/-! Keeping r+1 free transfer steps at each end of the inserted segment,
ising-ii/lateral.md, lines 57–66, and os/vector/bridge.md, lines 97–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Prism Lateral

variable {X : Type} [TopologicalSpace X]

def pad (U : ℤ → C(X × X, ℝ)) (s : ℤ) (m : ℕ) (v : ℤ) : C(X × X, ℝ) :=
  if s ≤ v ∧ v < s + m then U v else 1

variable [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [T2Space X] (A : Transfer X)

private theorem run_append (U : ℤ → C(X × X, ℝ)) (s : ℤ) (m n : ℕ) (G : C(X, ℝ)) :
    run A U s (m + n) G = run A U s m (run A U (s + m) n G) := by
  induction m generalizing s with
  | zero => simp [run_zero]
  | succ m ih =>
    rw [Nat.succ_add, run_succ, run_succ A U s m, ih, show s + 1 + m = s + m.succ by omega]

private theorem run_on {U V : ℤ → C(X × X, ℝ)} {s : ℤ} {n : ℕ}
    (h : ∀ v : ℤ, s ≤ v → v < s + n → U v = V v) (G : C(X, ℝ)) :
    run A U s n G = run A V s n G := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ A V, h s le_rfl (by omega), ih (fun v hv hv' => h v (by omega) (by omega))]

private theorem run_plain (s : ℤ) (n : ℕ) (G : C(X, ℝ)) :
    run A (fun _ => 1) s n G = A.evolve^[n] G := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run_succ, push_one, ih, Function.iterate_succ_apply']

private theorem pairing_iterate (n : ℕ) (F G : C(X, ℝ)) :
    A.pairing F (A.evolve^[n] G) = A.pairing (A.evolve^[n] F) G := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', A.evolve_symm, ih, Function.iterate_succ_apply]

theorem pairing_pad (U : ℤ → C(X × X, ℝ)) (s : ℤ) (m r : ℕ) (x y : X) :
    A.pairing (A.T x) (run A (pad U s m) (s - r) (r + m + r) (A.T y)) =
      A.pairing (power A r x) (run A U s m (power A r y)) := by
  have left (v : ℤ) (_ : s - r ≤ v) (hv : v < s - r + r) :
      pad U s m v = (1 : C(X × X, ℝ)) := by
    rw [pad, ite_eq_right (by omega)]
  have mid (v : ℤ) (hv : s ≤ v) (hv' : v < s + m) : pad U s m v = U v := by
    rw [pad, ite_eq_left ⟨hv, hv'⟩]
  have right (v : ℤ) (hv : s + m ≤ v) (_ : v < s + m + r) :
      pad U s m v = (1 : C(X × X, ℝ)) := by
    rw [pad, ite_eq_right (by omega)]
  rw [add_assoc r m r, run_append, sub_add_cancel, run_append A _ s m r,
    run_on A (V := fun _ => 1) left, run_on A mid, run_on A (V := fun _ => 1) right,
    run_plain, run_plain, pairing_iterate]
  rfl

theorem pairing_one (s : ℤ) (n : ℕ) (x y : X) :
    A.pairing (A.T x) (run A (fun _ => 1) s n (A.T y)) = power A (n + 1) x y := by
  rw [run_plain, ← zero_add n, power_add, power_zero, zero_add]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
end
