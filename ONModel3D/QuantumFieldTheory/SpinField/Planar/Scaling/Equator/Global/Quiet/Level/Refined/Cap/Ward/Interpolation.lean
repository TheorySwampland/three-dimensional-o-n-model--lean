module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Rapid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! High differences of a symmetric form. A projected vector in
one slot controls the square of the pairing, so that only one
of the two input differences has to be small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Set Filter
open scoped Topology fwdDiff

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Submodule ℝ E} {L : E →ₗ[ℝ] H} {B : E → E → ℝ} {C D t : ℝ}
    {n k : ℕ} {x : ℕ → E}

structure Interpolated (S : Submodule ℝ E) (L : E →ₗ[ℝ] H) (B : E → E → ℝ) (C : ℝ) :
    Prop where
  split : Difference.Split B S
  symmetric : ∀ x y, B x y = B y x
  bound : ∀ x ∈ S, ∀ y ∈ S, B x y ^ 2 ≤ C * ‖L x‖ * ‖x‖ * ‖y‖^2

namespace Interpolated

private theorem map_diff (L : E →ₗ[ℝ] H) (x : ℕ → E) (m i : ℕ) :
    L ((fwdDiff (1:ℕ))^[i] x m) = (fwdDiff (1:ℕ))^[i] (fun j => L (x j)) m := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',fwdDiff,map_sub,Function.iterate_succ_apply',fwdDiff,ih,ih]

private theorem mixed (h : Interpolated S L B C) (hD : 1 ≤ D) (hc : C ≤ D)
    (ht : 0 < t) (hx : ∀ i, x i ∈ S) (hd : ∀ i, ‖x i‖ ≤ D)
    {z : ℕ → H} (hz : (fwdDiff (1:ℕ))^[n] z = 0)
    (he : ∀ i ≤ 4*n, ‖L (x i) - z i‖ ≤ (t^2)^n)
    (i j a b : ℕ) (hij : i+j = k) (hi : n ≤ i) (ha : a+i ≤ 4*n) :
    |B ((fwdDiff (1:ℕ))^[i] x a) ((fwdDiff (1:ℕ))^[j] x b)| ≤ 2^k * t^n * D^2 := by
  have hp := zero_lt_one.trans_le hD
  have hm (m l : ℕ) : (fwdDiff (1:ℕ))^[l] x m ∈ S :=
    Difference.closed (S := (S : Set E)) (fun _ hu _ hv => S.sub_mem hu hv) hx m l
  have hn (m l : ℕ) : ‖(fwdDiff (1:ℕ))^[l] x m‖ ≤ 2^l * D :=
    Difference.norm x m l (fun u _ => hd u)
  have hr : ‖L ((fwdDiff (1:ℕ))^[i] x a)‖ ≤ 2^i * (t^2)^n := by
    rw [map_diff]
    exact Difference.replacement (fun j => L (x j)) z he hz hi ha
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (h.bound _ (hm a i) _ (hm b j)).trans ?_
  calc
    _ ≤ D * (2^i * (t^2)^n) * (2^i*D) * (2^j*D)^2 := by
      have h₁ := hn a i
      have h₂ := hn b j
      gcongr
    _ = _ := by rw [← hij,pow_add,← pow_mul t,mul_comm 2 n,pow_mul]; ring

theorem estimate (h : Interpolated S L B C) (hD : 1 ≤ D) (hc : C ≤ D)
    (ht : 0 < t) (hx : ∀ i, x i ∈ S) (hd : ∀ i, ‖x i‖ ≤ D)
    {z : ℕ → H} (hz : (fwdDiff (1:ℕ))^[n] z = 0)
    (he : ∀ i ≤ 4*n, ‖L (x i) - z i‖ ≤ (t^2)^n)
    (hk : k ∈ Icc (2*n) (4*n)) :
    |(fwdDiff (1:ℕ))^[k] (fun i => B (x i) (x i)) 0| ≤ 2^k * (2^k * t^n * D^2) := by
  refine h.split.estimate x x k (fun _ hu _ hv => S.sub_mem hu hv) hx hx ?_
  intro i j a b hij ha hb
  rcases le_total n i with hi | hi
  · exact h.mixed hD hc ht hx hd hz he i j a b hij hi (ha.trans hk.2)
  rw [h.symmetric]
  exact h.mixed hD hc ht hx hd hz he j i b a ((add_comm _ _).trans hij)
    (by have := hk.1; omega) (hb.trans hk.2)

end Interpolated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
