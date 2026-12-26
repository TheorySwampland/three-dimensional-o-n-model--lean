module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General

/-! On an existing stack the distance to either endpoint controls
all new legs. For the innermost shell, the legs near the opposite
endpoint are instead separated by the width of the unit slab. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open QFTInfra.Foundation
open Collision.Ring (Stack)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)
open Vertical (center inward)

variable {ν : State} {z : UnitFn}

private theorem dist_band (e : Bool) {x : Point 2} {a : ℝ}
    (hx : a ≤ x 0 ∧ x 0 ≤ 1-a) : a ≤ dist (center e) x := by
  rw [dist_eq_norm]
  refine le_trans ?_ (norm_le_pi_norm _ 0)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  cases e
  · change a ≤ |0 - x 0|
    rw [zero_sub, abs_neg]
    exact hx.1.trans (le_abs_self _)
  · change a ≤ |Pole.tip 0 - x 0|
    rw [Pole.tip_apply]
    exact (show a ≤ 1 - x 0 by linarith only [hx.2]).trans (le_abs_self _)

section

variable {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack} {c : ℝ}

private theorem endpoint_front_at (hs : FitsAt Q A S) (hc : Room A S c) {e : Bool}
    {r : ℝ} (hr : 0 < r) (hrc : r ≤ c) (t : ℝ) {x : Point 2}
    (hx : dist x (center e) ≤ r/16 ∨ dist x (center (!e)) ≤ c)
    (j : Fin (S.length+1)) :
    ∀ y ∈ ((addAt S e Γ t r).zone j).region, (addAt S e Γ t r).radius j / 4 ≤ dist x y := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [addAt, Stack.push, Fin.cons_zero]
    intro y hy
    have hu : ‖inward e‖ = 1 := by cases e <;> simp [inward, Pole.tip_norm]
    have hd := Ring.shell_dist_at hu hr (show y ∈ (Γ.shell (center e) (inward e) r).region from hy)
    rcases hx with hx | hx
    · linarith only [hr, hx, hd.1, dist_triangle_left (center e) y x]
    have he : dist (center (!e)) (center e) = 1 := by
      cases e <;> simp [center, Pole.tip_norm]
    linarith only [hrc, hc.width, A.small, hx, he, hd.2,
      dist_triangle_right (center (!e)) (center e) y, dist_triangle_left (center (!e)) y x]
  · simp only [addAt, Stack.push, Fin.cons_succ]
    intro y hy
    obtain ⟨b,hb⟩ : ∃ b, dist x (center b) ≤ c := by
      rcases hx with hx | hx
      · exact ⟨e, by linarith only [hr, hrc, hx]⟩
      · exact ⟨!e, hx⟩
    have hd := dist_band b ((hs.safe k).band y hy)
    linarith only [hc.pos, hc.inner k, hd, hb, dist_triangle_left (center b) y x]

theorem front_at (hs : FitsAt Q A S) (hc : Room A S c) {e : Bool} {r t : ℝ}
    (hr : 0 < r) (hrc : r ≤ c) (hp : FitsAt Q A (addAt S e Γ t r))
    {n : ℕ} {P N : Legs} (hf : Fresh A e c n P N) {U : Legs}
    (hU : ∀ l ∈ U, dist (point n l.2) (center e) ≤ r/16) :
    Ring.Front n (addAt S e Γ t r).radius (addAt S e Γ t r).zone (fun _ => A.ρ) (U ++ P) N where
  left i hi j y hy := by
    rcases List.mem_append.mp hi with hi | hi
    · exact endpoint_front_at hs hc hr hrc t (.inl (hU i hi)) j y hy
    rcases hf.left i hi with hb | he
    · exact (hp.safe j).apart _ hb y hy
    exact endpoint_front_at hs hc hr hrc t (e := e) (.inr he) j y hy
  right i hi j y hy := by
    have hd := (hp.safe j).away _ (hf.right i hi) y hy
    linarith only [hd, A.pos]
  plain i hi l hl he := by
    rcases List.mem_append.mp hi with hi | hi
    · have hd := dist_band e (A.time _ (hf.right l hl))
      linarith only [hd, hU i hi, hrc, hc.width, A.pos,
        dist_triangle_left (center e) (point n l.2) (point n i.2)]
    exact hf.plain i hi l hl he

theorem cost_bound_at (Q : BudgetAt ν z Γ) (A : Band) (t : ℝ) {P N : Legs} {d : ℕ}
    (hP : P.length ≤ d) (hN : N.length ≤ d) :
    Replica.Layer.penalty d Q.T * (Q.M * |t|)^2 * Ring.massAt Γ (fun _ => A.ρ) P N ≤
      costAt Q A d * t^2 := by
  have hf := (Γ.pos A.pos).le
  have hm : Ring.massAt Γ (fun _ => A.ρ) P N ≤
      (32:ℝ)^(d+d) * max 1 (Γ.rate A.ρ)^d := by
    rw [Ring.massAt, List.map_const', List.prod_replicate]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add hP hN))
      ((pow_le_pow_left₀ hf (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hN))
      (pow_nonneg hf _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (Replica.Layer.penalty_nonneg d Q.total) (sq_nonneg _))).trans_eq ?_
  rw [costAt, mul_pow, sq_abs]
  ring

end

variable {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {c : ℝ}

theorem front (hs : Fits Q A S) (hc : Room A S c) {e : Bool} {r t : ℝ}
    (hr : 0 < r) (hrc : r ≤ c) (hp : Fits Q A (add S e Δ t r))
    {n : ℕ} {P N : Legs} (hf : Fresh A e c n P N) {U : Legs}
    (hU : ∀ l ∈ U, dist (point n l.2) (center e) ≤ r/16) :
    Ring.Front n (add S e Δ t r).radius (add S e Δ t r).zone (fun _ => A.ρ) (U ++ P) N :=
  front_at hs.general hc hr hrc hp.general hf hU

theorem cost_bound (Q : Budget ν z Δ) (A : Band) (t : ℝ) {P N : Legs} {d : ℕ}
    (hP : P.length ≤ d) (hN : N.length ≤ d) :
    Replica.Layer.penalty d Q.T * (Q.M * |t|)^2 * Ring.mass Δ (fun _ => A.ρ) P N ≤
      cost Q A d * t^2 :=
  cost_bound_at Q.general A t hP hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
