module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Sphere
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The representatives of two bonds near a site are joined by two rays and a
sphere, whose bonds all have a conductance at least the inverse of a multiple of
the weight of the site, continuity/span.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Directional (adjacent)
open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β : ℝ} {x y : Site → ℝ} {i : Site} {n : ℕ}

/-- The four parts of the weight are positive, so each is at most the weight. -/
theorem weight_parts (hβ : 0 < β) (hn : 1 ≤ n) (hx : ∀ z ∈ move i (box (reach n)), 0 < x z)
    (hy : ∀ z ∈ move i (box (reach n)), 0 < y z) :
    1 ≤ weight β x y n i ∧ (hub β x y n i)⁻¹ ≤ weight β x y n i ∧
      (∀ e ∈ near i,
        (fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e))⁻¹ ≤ weight β x y n i) ∧
      (∑ z ∈ adjacent i, x z)⁻¹ ≤ weight β x y n i ∧
        (∑ z ∈ adjacent i, y z)⁻¹ ≤ weight β x y n i := by
  have hr : reach n = 3 * n + 5 := rfl
  have h4 := margin_eq
  have h1 : 0 < hub β x y n i := (hub_shape hn (r := reach n) (by omega)).pos hβ hx hy
  have h2 (e) (he : e ∈ near i) :
      0 < fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e) :=
    add_pos ((fan_shape (r := reach n) (by omega) (mem_near.mp he).1 (by omega)).pos hβ hx hy)
      ((fan_shape (r := reach n) (by omega) (mem_near.mp he).2 (by omega)).pos hβ hx hy)
  have hw (z) (hz : z ∈ adjacent i) : z ∈ move i (box (reach n)) :=
    adjacent_mem hz (self_mem_window (r := 0)) (by omega)
  have h3 : 0 ≤ (∑ z ∈ adjacent i, x z)⁻¹ :=
    inv_nonneg.mpr (Finset.sum_nonneg fun z hz => (hx z (hw z hz)).le)
  have h4 : 0 ≤ (∑ z ∈ adjacent i, y z)⁻¹ :=
    inv_nonneg.mpr (Finset.sum_nonneg fun z hz => (hy z (hw z hz)).le)
  have h5 := inv_nonneg.mpr h1.le
  have h6 (e) (he : e ∈ near i) := inv_nonneg.mpr (h2 e he).le
  have h7 := Finset.sum_nonneg h6
  rw [weight]
  refine ⟨by linarith only [h3, h4, h5, h7], by linarith only [h3, h4, h7], fun e he => ?_,
    by linarith only [h4, h5, h7], by linarith only [h3, h5, h7]⟩
  have h8 := Finset.single_le_sum h6 he
  linarith only [h3, h4, h5, h8]

/-- A sum of inverses which is at most C bounds every member below. -/
theorem le_of_sum_inv {ι : Type*} {s : Finset ι} {f : ι → ℝ} {C : ℝ} (hf : ∀ j ∈ s, 0 < f j)
    (h : ∑ j ∈ s, (f j)⁻¹ ≤ C) {j : ι} (hj : j ∈ s) : C⁻¹ ≤ f j :=
  inv_le_of_inv_le₀ (hf j hj)
    ((Finset.single_le_sum (fun k hk => (inv_pos.mpr (hf k hk)).le) hj).trans h)

/-- If the inverse of a sum of inverses is at most C, some member is at most
the number of the members times C. -/
theorem exists_le_of_inv_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ j ∈ s, 0 < f j) (h : (∑ j ∈ s, (f j)⁻¹)⁻¹ ≤ C) : ∃ j ∈ s, f j ≤ s.card * C := by
  have h0 : 0 < ∑ j ∈ s, (f j)⁻¹ := Finset.sum_pos (fun j hj => inv_pos.mpr (hf j hj)) hs
  have hC : 0 < C := (inv_pos.mpr h0).trans_le h
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  by_contra hn
  push Not at hn
  have h1 : ∑ j ∈ s, (f j)⁻¹ < ∑ _j ∈ s, (s.card * C)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hs fun j hj => inv_strictAnti₀ (by positivity) (hn j hj)
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv, mul_inv_cancel_left₀ hc.ne'] at h1
  exact absurd (inv_le_of_inv_le₀ h0 h) (not_le.mpr h1)

section Good

variable (hβ : 0 < β) (hn : 4 ≤ n) (hx : ∀ z ∈ move i (box (reach n)), 0 < x z)
  (hy : ∀ z ∈ move i (box (reach n)), 0 < y z)

include hβ hn hx hy

/-- One ray from the representative has large conductances. -/
theorem pick_ray {e : LatticeBond} (he : e ∈ near i) :
    pick β x y n e ∈ move i (box margin) ∧ ∃ d, ∀ k < 3 * n,
      (12 * (n + 1) * weight β x y n i)⁻¹ ≤ conduct β x y (pick β x y n e + k • step d)
        (pick β x y n e + (k + 1) • step d) := by
  have hr : reach n = 3 * n + 5 := rfl
  have h4 := margin_eq
  obtain ⟨h0, -, h1, -⟩ := weight_parts hβ (by omega) hx hy
  obtain ⟨m1, m2⟩ := mem_near.mp he
  let p := pick β x y n e
  have hp : p ∈ move i (box margin) := by
    change pick β x y n e ∈ _
    rw [pick]
    split_ifs
    exacts [m1, m2]
  have hf (v) (hv : v ∈ move i (box margin)) : 0 < fan β x y (3 * n) v :=
    (fan_shape (r := reach n) (by omega) hv (by omega)).pos hβ hx hy
  have h2 : (fan β x y (3 * n) p)⁻¹ ≤ 2 * weight β x y n i := by
    have h3 : fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e) ≤ 2 * fan β x y (3 * n) p := by
      change _ ≤ 2 * fan β x y (3 * n) (pick β x y n e)
      rw [pick]
      split_ifs with h
      · linarith only [h]
      · linarith only [not_le.mp h]
    have h4 := inv_anti₀ (add_pos (hf _ m1) (hf _ m2)) h3
    rw [mul_inv] at h4
    linarith only [h4.trans (h1 e he)]
  have hs (d) : 0 < ray β x y (3 * n) p d :=
    (ray_shape (r := reach n) (by omega) hp (by omega) d).pos hβ hx hy
  obtain ⟨d, -, hd⟩ := exists_le_of_inv_sum Finset.univ_nonempty (fun d _ => hs d) h2
  have hc : ((Finset.univ : Finset (Fin 3 × Bool)).card : ℝ) = 6 := by simp
  rw [hc] at hd
  refine ⟨hp, d, fun k hk => ?_⟩
  refine le_of_sum_inv (f := fun k => conduct β x y (p + k • step d) (p + (k + 1) • step d))
    (fun k hk => ?_) (hd.trans ?_) (Finset.mem_range.mpr hk)
  · have := Finset.mem_range.mp hk
    exact (Shape.wire (Finset.mem_coe.mpr (along_mem hp (by omega) d))
      (Finset.mem_coe.mpr (along_mem hp (by omega) d))).pos hβ hx hy
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (zero_le_one.trans h0)
    linarith only [this]

/-- One sphere has large conductances. -/
theorem exists_sphere : ∃ l ∈ Finset.Icc n (2 * n), ∀ e ∈ bondsIn (sphere i l),
    (12 * (n + 1) * weight β x y n i)⁻¹ ≤ conduct β x y e.1 (target e) := by
  have hr : reach n = 3 * n + 5 := rfl
  have h4 := margin_eq
  obtain ⟨h0, h1, -⟩ := weight_parts hβ (by omega) hx hy
  have hm {l : ℕ} (hl : l ∈ Finset.Icc n (2 * n)) {z : Site} (hz : z ∈ sphere i l) :
      z ∈ move i (box (reach n)) :=
    window_mono ((Finset.mem_Icc.mp hl).2.trans (by omega)) (Finset.mem_filter.mp hz).1
  have hc {l : ℕ} (hl : l ∈ Finset.Icc n (2 * n)) (e) (he : e ∈ bondsIn (sphere i l)) :
      0 < conduct β x y e.1 (target e) :=
    (Shape.wire (Finset.mem_coe.mpr (hm hl (mem_bondsIn.mp he).1))
      (Finset.mem_coe.mpr (hm hl (mem_bondsIn.mp he).2))).pos hβ hx hy
  obtain ⟨l, hl, h2⟩ := exists_le_of_inv_sum (f := fun l => shell β x y i l)
    ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun l hl => Finset.sum_pos
      (fun e he => inv_pos.mpr (hc hl e he))
        (sphere_bonds (by have := (Finset.mem_Icc.mp hl).1; omega) i)) h1
  refine ⟨l, hl, fun e he => le_of_sum_inv (hc hl) (h2.trans ?_) he⟩
  have hcard : ((Finset.Icc n (2 * n)).card : ℝ) = n + 1 := by
    rw [Nat.card_Icc, show 2 * n + 1 - n = n + 1 by omega]
    push_cast
    ring
  rw [hcard]
  have := mul_nonneg (by positivity : (0:ℝ) ≤ n + 1) (zero_le_one.trans h0)
  linarith only [this]

/-- The representatives of two bonds, continuity/span.md (2). -/
theorem pick_change (u : Site → ℝ) {e f : LatticeBond} (he : e ∈ near i)
    (hf : f ∈ near i) :
    (u (pick β x y n e) - u (pick β x y n f)) ^ 2 ≤
      (32 * n) ^ 2 * (12 * (n + 1)) * weight β x y n i * energyNear β x y n i u := by
  have hr : reach n = 3 * n + 5 := rfl
  have h4 := margin_eq
  obtain ⟨h0, -⟩ := weight_parts hβ (by omega) hx hy
  let θ := (12 * (n + 1) * weight β x y n i)⁻¹
  have hθ : 0 < θ := inv_pos.mpr (by have := zero_lt_one.trans_le h0; positivity)
  let δ := Real.sqrt (energyNear β x y n i u / θ)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hc (e) (he : e ∈ bondsIn (move i (box (reach n)))) : 0 ≤ conduct β x y e.1 (target e) :=
    ((Shape.wire (Finset.mem_coe.mpr (mem_bondsIn.mp he).1)
      (Finset.mem_coe.mpr (mem_bondsIn.mp he).2)).pos hβ hx hy).le
  obtain ⟨l, hl, h1⟩ := exists_sphere hβ hn hx hy
  obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
  have h2 (e) (he : e ∈ bondsIn (sphere i l)) : |u (target e) - u e.1| ≤ δ := by
    have hw {z : Site} (hz : z ∈ sphere i l) : z ∈ move i (box (reach n)) :=
      window_mono (by omega) (Finset.mem_filter.mp hz).1
    exact bond_change (d := (e.2, true)) hθ hc (hw (mem_bondsIn.mp he).1)
      (hw (mem_bondsIn.mp he).2) (h1 e he) u
  have h3 {e : LatticeBond} (he : e ∈ near i) :
      ∃ z ∈ sphere i l, |u z - u (pick β x y n e)| ≤ 3 * n * δ := by
    obtain ⟨hp, d, hd⟩ := pick_ray hβ hn hx hy he
    obtain ⟨k, hk, hz⟩ := ray_sphere hp (l := l) (by omega) d
    refine ⟨_, hz, (along_change (n := 3 * n) (δ := δ) (fun k hk => ?_) (by omega)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 3 * n)) hδ)⟩
    have h4 := bond_change (d := d) hθ hc (v := pick β x y n e + k • step d)
      (along_mem hp (by omega) d) (by
        rw [add_assoc, ← succ_nsmul]
        exact along_mem hp (by omega) d) (by
        rw [add_assoc, ← succ_nsmul]
        exact hd k hk) u
    rwa [add_assoc, ← succ_nsmul] at h4
  obtain ⟨z, hz, h4⟩ := h3 he
  obtain ⟨w, hw, h5⟩ := h3 hf
  have h6 := sphere_change h2 hδ hz hw
  have h7 : 12 * l * δ ≤ 12 * (2 * n) * δ := by
    have : (l:ℝ) ≤ 2 * n := by exact_mod_cast hl2
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) hδ
  have h8 : |u (pick β x y n e) - u (pick β x y n f)| ≤ 32 * n * δ := by
    have a1 := abs_sub_le (u (pick β x y n e)) (u z) (u (pick β x y n f))
    have a2 := abs_sub_le (u z) (u w) (u (pick β x y n f))
    rw [abs_sub_comm (u (pick β x y n e)) (u z)] at a1
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ
    linarith only [a1, a2, h4, h5, h6, h7, this]
  have hE : 0 ≤ energyNear β x y n i u :=
    Finset.sum_nonneg fun e he => mul_nonneg (hc e he) (sq_nonneg _)
  calc _ = |u (pick β x y n e) - u (pick β x y n f)| ^ 2 := (sq_abs _).symm
    _ ≤ (32 * n * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h8 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hE hθ.le), div_inv_eq_mul]
      ring

end Good

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
