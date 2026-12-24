module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Join
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Quiet
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Descent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! If the amplitudes in a box around a site cost at most 3.85 s and the heights
are controlled by the amplitudes near them, the weight of the site is at most a
multiple of exp (0.98 s), continuity/span.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open Directional (adjacent)
open Stiffness.Geometry (bondsIn mem_bondsIn)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {β c s : ℝ} {A B x y : Site → ℝ} {i : Site} {n J : ℕ}

theorem card_window (i : Site) (r : ℕ) : (move i (box r)).card = (box r).card := Finset.card_map _

theorem card_bondsIn_le {Q : Finset Site} : (bondsIn Q).card ≤ Q.card * 3 :=
  (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product]; simp)

section Bound

variable (hβ : 0 < β) (hc : 0 ≤ c) (hs : 0 < s) (hn : n = 771 * (2 * J + 1))
  (hx : ∀ z, 0 < x z) (hy : ∀ z, 0 < y z) (hA : Falls c A fun z => -Real.log (x z))
  (hB : Falls c B fun z => -Real.log (y z))
  (hM : ∑ z ∈ move i (box (7 * n)), (A z + B z) ≤ 77 / 40 * s)
  (hf : ∀ u ∈ move i (box (6 * n)), -Real.log (x u) + -Real.log (y u) ≤
    ∑ z ∈ move u (box J), 2 * (A z + B z) + s / 200)

/-- The largest cost of a bond which the weight needs. -/
def peak (n : ℕ) (c s : ℝ) : ℝ := 49 / 50 * s + (14 * n + 1) * c

include hs hn hA hB hM hf in
/-- A sphere with cheap heights in each of the two shells. -/
theorem exists_calm {m : ℕ} (hm : m ≤ 5) : ∃ l, m * n ≤ l ∧ l ≤ (m + 1) * n ∧
    ∀ z ∈ sphere i l, -Real.log (x z) + -Real.log (y z) ≤ s / 100 := by
  have hJ : J ≤ n := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = 771 := ⟨_, rfl⟩
  rw [← hh] at hn
  have e : m * n + h * (2 * J + 1) = (m + 1) * n := by rw [← hn]; ring
  have h6 : (m + 1) * n ≤ 6 * n := Nat.mul_le_mul_right n (by omega)
  obtain ⟨l, h1, h2, h3⟩ := exists_quiet (J := J) (i := i) (n := m * n) (h := h) (r := 7 * n)
    (t := fun z => 2 * (A z + B z)) (f := fun z => -Real.log (x z) + -Real.log (y z))
    (M := 77 / 20 * s) (ζ := s / 200)
    (fun z => mul_nonneg zero_le_two (add_nonneg (hA.amplitude z) (hB.amplitude z)))
    (by rw [← Finset.mul_sum]; linarith only [hM]) (by omega)
    (by rw [hh]; push_cast; linarith only [hs])
    (fun u hu => hf u (window_mono (by omega) hu))
  exact ⟨l, h1, by omega, fun z hz => (h3 z hz).trans_eq (by ring)⟩

include hβ hc hs hn hx hy hA hB hM hf

theorem hub_le : (hub β x y n i)⁻¹ ≤ 3 * (box (2 * n)).card / β * Real.exp (peak n c s) := by
  obtain ⟨l, h1, h2, h3⟩ := exists_calm hs hn hA hB hM hf (m := 1) (by norm_num)
  have hl : l ∈ Finset.Icc n (2 * n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hQ : s / 50 ≤ peak n c s := by
    have : 0 ≤ (14 * n + 1) * c := by positivity
    rw [peak]
    linarith only [this, hs]
  have h4 (e) (he : e ∈ bondsIn (sphere i l)) :
      (conduct β x y e.1 (target e))⁻¹ ≤ β⁻¹ * Real.exp (peak n c s) := by
    obtain ⟨h5, h6⟩ := mem_bondsIn.mp he
    have h7 := conduct_ge (q := peak n c s) hβ.le hx hy (u := e.1) (w := target e) (.inl (by
      linarith only [h3 _ h5, h3 _ h6, hQ, hA.height (target e), hB.height e.1]))
    refine (inv_anti₀ (mul_pos hβ (Real.exp_pos _)) h7).trans_eq ?_
    rw [mul_inv, Real.exp_neg, inv_inv]
  have hp (l) (hl : 1 ≤ l) : 0 < shell β x y i l := Finset.sum_pos (fun e _ => inv_pos.mpr
    ((Shape.wire (S := Set.univ) trivial trivial).pos hβ (fun z _ => hx z) fun z _ => hy z))
      (sphere_bonds hl i)
  have h5 : shell β x y i l ≤ 3 * (box (2 * n)).card / β * Real.exp (peak n c s) := by
    refine (Finset.sum_le_card_nsmul _ _ _ h4).trans ?_
    have h6 : ((bondsIn (sphere i l)).card : ℝ) ≤ 3 * (box (2 * n)).card := by
      have h7 : (sphere i l).card ≤ (box (2 * n)).card :=
        (Finset.card_le_card fun z hz => window_mono (by omega : l ≤ 2 * n)
          (Finset.mem_filter.mp hz).1).trans_eq (card_window i _)
      have := card_bondsIn_le (Q := sphere i l)
      exact_mod_cast (by omega : (bondsIn (sphere i l)).card ≤ 3 * (box (2 * n)).card)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans_eq ?_
    ring
  refine le_trans ?_ h5
  have h6 := Finset.single_le_sum (f := fun l => (shell β x y i l)⁻¹)
    (fun l hl => inv_nonneg.mpr (hp l (by have := (Finset.mem_Icc.mp hl).1; omega)).le) hl
  exact inv_le_of_inv_le₀ (hp l (by omega)) h6

omit hβ hc hx hy in
/-- The far end of a cheap ray. -/
theorem exists_end {v : Site} (hv : v ∈ move i (box margin)) (d : Fin 3 × Bool) :
    ∃ m, 3 * n ≤ m ∧ m ≤ 6 * n + margin ∧
      -Real.log (x (v + m • step d)) + -Real.log (y (v + m • step d)) ≤ s / 100 := by
  have h4 := margin_eq
  obtain ⟨l, h1, h2, h3⟩ := exists_calm hs hn hA hB hM hf (m := 5) (by norm_num)
  obtain ⟨m, h5, h6⟩ := ray_sphere hv (by omega : margin ≤ l) d
  refine ⟨m, ?_, by omega, h3 _ h6⟩
  obtain ⟨j, hj⟩ := (mem_sphere.mp h6).2
  have h7 := mem_window.mp (along_mem hv (le_refl (margin + m)) d) j
  rw [hj] at h7
  have h8 : l ≤ margin + m := by exact_mod_cast h7
  omega

theorem fans_le {e : LatticeBond} (he : e ∈ near i) :
    (fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e))⁻¹ ≤
      3 * n / β * Real.exp (peak n c s) := by
  have h4 := margin_eq
  obtain ⟨m1, m2⟩ := mem_near.mp he
  have hv (b : Bool) : tip e.1 e.2 b ∈ move i (box margin) := by
    cases b
    · exact m1
    · exact m2
  obtain ⟨b, d, h1⟩ := exists_fork (L := 6 * n + margin) (l := margin) (r := 7 * n)
    (fun z => add_nonneg (hA.amplitude z) (hB.amplitude z)) hv (by omega) hM
  let v := tip e.1 e.2 b
  obtain ⟨m, h2, h3, h5⟩ := exists_end hs hn hA hB hM hf (hv b) d
  have hpos (u w : Site) : 0 < conduct β x y u w :=
    (Shape.wire (S := Set.univ) trivial trivial).pos hβ (fun z _ => hx z) fun z _ => hy z
  have h6 (k) (hk : k ∈ Finset.range (3 * n)) :
      (conduct β x y (v + k • step d) (v + (k + 1) • step d))⁻¹ ≤ β⁻¹ * Real.exp (peak n c s) := by
    have h7 := bond_pair hA hB hc (by have := Finset.mem_range.mp hk; omega : k < m) h3 h5
    have h8 : A v + B v + 2 * toll (fun z => A z + B z) (6 * n + margin) v d + s / 100 +
        (2 * m + 1) * c ≤ peak n c s := by
      have h9 : (m:ℝ) ≤ 7 * n := by exact_mod_cast (by omega : m ≤ 7 * n)
      have h10 := mul_le_mul_of_nonneg_right h9 hc
      rw [peak]
      linarith only [h1, h10, hs]
    have h9 := conduct_ge hβ.le hx hy (h7.imp (·.trans h8) (·.trans h8))
    refine (inv_anti₀ (mul_pos hβ (Real.exp_pos _)) h9).trans_eq ?_
    rw [mul_inv, Real.exp_neg, inv_inv]
  have h7 : ray β x y (3 * n) v d ≤ 3 * n / β * Real.exp (peak n c s) := by
    refine (Finset.sum_le_card_nsmul _ _ _ h6).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hray (u d) : 0 < ray β x y (3 * n) u d :=
    Finset.sum_pos (fun k _ => inv_pos.mpr (hpos _ _)) (Finset.nonempty_range_iff.mpr (by omega))
  have hfan (u) : 0 < fan β x y (3 * n) u :=
    Finset.sum_pos (fun d _ => inv_pos.mpr (hray u d)) Finset.univ_nonempty
  have h8 : (ray β x y (3 * n) v d)⁻¹ ≤ fan β x y (3 * n) v :=
    Finset.single_le_sum (f := fun d => (ray β x y (3 * n) v d)⁻¹)
      (fun d _ => (inv_pos.mpr (hray v d)).le) (Finset.mem_univ d)
  have h9 : fan β x y (3 * n) v ≤ fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e) := by
    change fan β x y (3 * n) (tip e.1 e.2 b) ≤ _
    cases b
    · exact le_add_of_nonneg_right (hfan _).le
    · exact le_add_of_nonneg_left (hfan _).le
  exact (inv_le_of_inv_le₀ (hray v d) (h8.trans h9)).trans h7

omit hβ in
/-- The nearest heights of one colour. -/
theorem heights_le : (∑ z ∈ adjacent i, x z)⁻¹ ≤ Real.exp (peak n c s) ∧
    (∑ z ∈ adjacent i, y z)⁻¹ ≤ Real.exp (peak n c s) := by
  have h4 := margin_eq
  obtain ⟨d, h1⟩ := exists_leg (L := 6 * n + margin) (r := 7 * n)
    (fun z => add_nonneg (hA.amplitude z) (hB.amplitude z)) (by omega) hM
  obtain ⟨m, h2, h3, h5⟩ := exists_end hs hn hA hB hM hf self_mem_window d
  have h6 := beyond_pair hA hB hc le_rfl (by omega : 1 ≤ m) le_rfl (by omega : 1 ≤ m) h3 h5
  have h7 : 2 * toll (fun z => A z + B z) (6 * n + margin) i d + s / 100 + 2 * m * c ≤
      peak n c s := by
    have h9 : (m:ℝ) ≤ 7 * n := by exact_mod_cast (by omega : m ≤ 7 * n)
    have h10 := mul_le_mul_of_nonneg_right h9 hc
    rw [peak]
    linarith only [h1, h10, hs, hc]
  rw [one_smul] at h6
  have key {f : Site → ℝ} (hf : ∀ z, 0 < f z) (h : -Real.log (f (i + step d)) ≤ peak n c s) :
      (∑ z ∈ adjacent i, f z)⁻¹ ≤ Real.exp (peak n c s) := by
    have h8 := Finset.single_le_sum (f := f) (fun z _ => (hf z).le) (step_adjacent i d)
    refine (inv_anti₀ (hf _) h8).trans ?_
    rw [← Real.exp_log (inv_pos.mpr (hf (i + step d))), Real.log_inv]
    exact Real.exp_le_exp.mpr h
  exact ⟨key hx (by linarith only [h6, h7, hB.height (i + step d)]),
    key hy (by linarith only [h6, h7, hA.height (i + step d)])⟩

/-- The weight of a good site, continuity/span.md section 3. -/
theorem weight_le : weight β x y n i ≤ (3 + 3 * (box (2 * n)).card / β +
    9 * n * (box margin).card / β) * Real.exp (peak n c s) := by
  have h1 := hub_le hβ hc hs hn hx hy hA hB hM hf
  obtain ⟨h2, h3⟩ := heights_le hc hs hn hx hy hA hB hM hf
  have h4 : ∑ e ∈ near i, (fan β x y (3 * n) e.1 + fan β x y (3 * n) (target e))⁻¹ ≤
      9 * n * (box margin).card / β * Real.exp (peak n c s) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun e he =>
      fans_le hβ hc hs hn hx hy hA hB hM hf he).trans ?_
    have h5 : ((near i).card : ℝ) ≤ 3 * (box margin).card := by
      have h6 := card_bondsIn_le (Q := move i (box margin))
      rw [card_window] at h6
      exact_mod_cast (by rw [near]; omega : (near i).card ≤ 3 * (box margin).card)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
    ring
  have h5 : 1 ≤ Real.exp (peak n c s) := Real.one_le_exp (by rw [peak]; positivity)
  rw [weight]
  linarith only [h1, h2, h3, h4, h5]

end Bound

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
