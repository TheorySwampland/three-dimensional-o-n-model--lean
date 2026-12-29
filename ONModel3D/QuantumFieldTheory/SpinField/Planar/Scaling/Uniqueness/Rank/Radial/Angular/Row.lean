module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Control

/-! Row estimates for successive signed insertions. The mass of an old leg
decays by at least one half per step, leaving room for four new edges.
Across the reflection sphere the total mass bounds both cross terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {Δ s C : ℝ}


private theorem entry_le (p q : Bool) {x y : ℝ} (hx : x ≤ 1) (hy : 0 < y)
    (z w : Point 2) (Δ : ℝ) :
    (if p = q then 0 else x * y * edge Δ z w) ≤ y * edge Δ z w := by
  split
  · exact mul_nonneg hy.le (edge_nonneg ..)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hy.le hx) (edge_nonneg ..)

private theorem row_cost {n : ℕ} {b : Fin n → ℝ} {z : Config 2 n}
    (hb : ∀ i, 0 < b i) (ht : (∑ j, b j * mass Δ (z j)) ≤ 8)
    {x : ℝ} (hx : x ≤ 1) (p : Bool) (q : Fin n → Bool)
    (w : Point 2) (y : Config 2 n)
    (he : ∀ j, edge Δ w (y j) ≤ cost Δ * mass Δ (z j)) :
    (∑ j, if p = q j then 0 else x * b j * edge Δ w (y j)) ≤ cost Δ * 8 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (cost_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm (cost Δ)]
  exact (entry_le p (q j) hx (hb j) w (y j) Δ).trans
    (mul_le_mul_of_nonneg_left (he j) (hb j).le)

theorem budget (hd : 1/2 < Δ) {C : ℝ} (hC : 1 ≤ C) (a : Sheet) :
    ∃ b : Fin a.n → ℝ, Budget Δ C a b := by
  have hd' : 0 < Δ := by linarith
  obtain ⟨b,h⟩ := control hd' (a.word fun _ => 0)
  refine ⟨b,h.pos,h.le,h.total.trans (by norm_num),fun i => ?_⟩
  have hi : (∑ j, slot Δ a.q a.z b i j) ≤ ∑ j, b j * edge Δ (a.z i) (a.z j) :=
    Finset.sum_le_sum fun j _ => entry_le _ _ (h.le i) (h.pos j) _ _ _
  have hr : (∑ j, b j * edge Δ (a.z i) (a.z j)) +
      2 * cost Δ * mass Δ (a.z i) ≤ 1 + 4 * cost Δ := h.row i
  have hm := mul_le_mul_of_nonneg_left (mass_le hd' (a.good.2.2 i).le) (cost_pos Δ).le
  linarith only [hi,hr,hm,hC,cost_pos Δ]

variable {P : Slice s} {a : Sheet} {b : Fin a.n → ℝ} {d : Fin P.n → ℝ}

private theorem Slice.decay (hd : 1/2 < Δ) (P : Slice s) : s ^ Δ ≤ 1/2 :=
  (Real.rpow_le_rpow P.pos.le P.small (by linarith : 0 ≤ Δ)).trans (shrink_decay hd)

private theorem Slice.separated (hd : 0 < Δ) (P : Slice s) (a : Sheet)
    (i : Fin P.n) (j : Fin a.n) :
    edge Δ (P.z i) (s • a.z j) ≤ cost Δ * mass Δ (a.z j) := by
  have hs : radius (s • a.z j) ≤ radius (P.z i) / 2 := by
    rw [radius_smul P.pos.le]
    linarith only [P.lower i,mul_lt_of_lt_one_right P.pos (a.good.2.2 j)]
  refine (edge_ratio hd (P.good.2.1 i) hs).trans
    (mul_le_mul_of_nonneg_left ?_ (cost_pos Δ).le)
  rw [div_le_iff₀ (mass_pos Δ (P.good.2.1 i)), mass_scale Δ P.pos, mul_comm (mass Δ (a.z j))]
  have ht : s ≤ radius (P.z i) := by linarith only [P.lower i,P.pos]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow P.pos.le ht hd.le) (mass_nonneg _ _)

private theorem Ready.sum_le (hP : Ready Δ C P d) {u : Fin P.n → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hu : ∀ i, u i ≤ v) : ∑ i, u i ≤ 4 * v := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.size) hv

theorem Budget.push (h : Budget Δ C a b) (hd : 1/2 < Δ) (hP : Ready Δ C P d) :
    Budget Δ C (P.push a) (Fin.append d b) := by
  have hd' : 0 < Δ := by linarith
  have hm (i) := mass_le hd' (P.good.2.2 i).le
  have hk := cost_pos Δ
  constructor
  · intro i
    change Fin (P.n+a.n) at i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hP.pos i
    | right i => rw [Fin.append_right]; exact h.pos i
  · intro i
    change Fin (P.n+a.n) at i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hP.le i
    | right i => rw [Fin.append_right]; exact h.le i
  · change (∑ j : Fin (P.n+a.n), Fin.append d b j * mass Δ (Fin.append P.z (s • a.z) j)) ≤ 8
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.smul_apply,
      mass_scale Δ P.pos, mul_left_comm (b _) (s ^ Δ), ← Finset.mul_sum]
    have hn := hP.sum_le (u := fun i => d i * mass Δ (P.z i)) zero_le_one fun i =>
      (mul_le_of_le_one_left (mass_nonneg _ _) (hP.le i)).trans (hm i)
    have ho := mul_le_mul_of_nonneg_left h.total (Real.rpow_nonneg P.pos.le Δ)
    linarith only [hn,ho,P.decay hd]
  intro i
  change Fin (P.n+a.n) at i
  change (∑ j : Fin (P.n+a.n), slot Δ (Fin.append P.q a.q) (Fin.append P.z (s • a.z))
    (Fin.append d b) i j) + 8 * cost Δ * mass Δ (Fin.append P.z (s • a.z) i) ≤ C + 16 * cost Δ
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.sum_univ_add, slot, Fin.append_left, Fin.append_right]
    have hc := row_cost h.pos h.total (hP.le i) (P.q i) a.q (P.z i) (s • a.z)
      (P.separated hd' a i)
    have hr := hP.row i
    simp only [slot] at hr
    linarith only [hr,hc,mul_le_mul_of_nonneg_left (hm i) hk.le]
  | right i =>
    simp only [Fin.sum_univ_add, slot, Fin.append_left, Fin.append_right,
      Pi.smul_apply, edge_scale Δ P.pos, mass_scale Δ P.pos]
    have hc : (∑ j, if a.q i = P.q j then 0 else b i * d j * edge Δ (s • a.z i) (P.z j)) ≤
        4 * (cost Δ * mass Δ (a.z i)) := by
      refine hP.sum_le (mul_nonneg hk.le (mass_nonneg _ _)) fun j => ?_
      refine (entry_le _ _ (h.le i) (hP.pos j) _ _ _).trans ?_
      rw [edge_comm]
      exact (mul_le_of_le_one_left (edge_nonneg ..) (hP.le j)).trans (P.separated hd' a j i)
    have hr := h.row i
    simp only [slot] at hr
    have hdec := mul_le_mul_of_nonneg_left (P.decay hd)
      (mul_nonneg hk.le (mass_nonneg Δ (a.z i)))
    linarith only [hc,hr,hdec]

theorem Budget.doubled (h : Budget Δ C a b) (hd : 1/2 < Δ)
    (hs : ∀ i, radius (a.z i) ≤ 1/2) (i : Fin (a.n+a.n)) :
    (∑ j, slot Δ (signs a.q) (positions a) (reflected b) i j) ≤ C + 24 * cost Δ := by
  have hd' : 0 < Δ := by linarith
  have hm (j) := mass_le hd' (a.good.2.2 j).le
  have hr (j) : (∑ k, slot Δ a.q a.z b j k) ≤ C + 16 * cost Δ :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (cost_pos _).le)
      (mass_nonneg _ _))).trans (h.row j)
  rw [Fin.sum_univ_add]
  unfold signs positions reflected slot
  cases i using Fin.addCases with
  | left i =>
    have he (j) : edge Δ (a.outer i) (a.outer j) = edge Δ (a.z i) (a.z j) :=
      edge_inv Δ (a.good.2.1 i) (a.good.2.1 j)
    have hq (p r : Bool) : (!p) = (!r) ↔ p = r := by cases p <;> cases r <;> decide
    simp only [Fin.append_left,Fin.append_right,he,hq]
    have hc := row_cost h.pos h.total (h.le i) (!(a.q i)) a.q (a.outer i) a.z fun j =>
      (edge_cross hd' (a.good.2.1 i) (hs i) (hs j)).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
          (mass_nonneg _ _) (hm i)) (cost_pos Δ).le)
    have hi := hr i
    simp only [slot] at hi
    linarith only [hi,hc]
  | right i =>
    simp only [Fin.append_left,Fin.append_right]
    have hc := row_cost h.pos h.total (h.le i) (a.q i) (fun j => !(a.q j)) (a.z i)
      a.outer fun j => by
        rw [edge_comm]
        exact (edge_cross hd' (a.good.2.1 j) (hs j) (hs i)).trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
            (mass_nonneg _ _) (hm i)) (cost_pos Δ).le)
    have hi := hr i
    simp only [slot] at hi
    linarith only [hi,hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
