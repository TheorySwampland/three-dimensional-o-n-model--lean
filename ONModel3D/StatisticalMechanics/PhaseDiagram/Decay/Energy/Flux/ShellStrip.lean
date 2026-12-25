module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green

/-! The sites of a strip of width `4 R` on a dyadic shell and on the faces of a
cube, and sums over the strip, non-gaussianity/reconnect/prefix.md, section
球壳和横向零动量的精确比较. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Finset
open Radial (rad shell face mem_shell mem_box_iff mem_box_coord shell_sum natAbs_le_rad)

theorem card_le_product {S : Finset Site} {t : Fin 3 → Finset ℤ} (h : ∀ x ∈ S, ∀ k, x k ∈ t k) :
    S.card ≤ (t 0).card * (t 1).card * (t 2).card := by
  have hs : S ⊆ Fintype.piFinset t := fun x hx => Fintype.mem_piFinset.mpr (h x hx)
  refine (card_le_card hs).trans ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_three]

theorem card_strip {R : ℕ} (hR : 0 < R) (h : ℕ) :
    (((shell h).filter fun x => (x 0).natAbs ≤ 2 * R).card : ℝ) ≤ 125 * (R * 4 ^ h) := by
  let t : Fin 3 → Finset ℤ := ![Icc (-(2 * R : ℤ)) (2 * R), Icc (-(2 ^ (h+1) : ℕ) : ℤ) (2 ^ (h+1) : ℕ),
    Icc (-(2 ^ (h+1) : ℕ) : ℤ) (2 ^ (h+1) : ℕ)]
  have h1 := card_le_product (S := (shell h).filter fun x => (x 0).natAbs ≤ 2 * R) (t := t)
    fun x hx k => by
      obtain ⟨h2, h3⟩ := mem_filter.mp hx
      have h4 := mem_box_coord.mp (mem_box_iff.mpr (mem_shell.mp h2).2.le)
      fin_cases k
      · exact mem_Icc.mpr (by change -(2 * R : ℤ) ≤ x 0 ∧ x 0 ≤ 2 * R; omega)
      · exact mem_Icc.mpr (h4 1)
      · exact mem_Icc.mpr (h4 2)
  have h5 : (t 0).card ≤ 5 * R := by
    change (Icc (-(2 * R : ℤ)) (2 * R)).card ≤ _
    rw [Int.card_Icc]
    omega
  have h6 : 0 < 2 ^ h := Nat.two_pow_pos h
  have h7 : (Icc (-(2 ^ (h+1) : ℕ) : ℤ) (2 ^ (h+1) : ℕ)).card ≤ 5 * 2 ^ h := by
    rw [Int.card_Icc, pow_succ]
    omega
  have h8 : ((shell h).filter fun x => (x 0).natAbs ≤ 2 * R).card ≤
      5 * R * (5 * 2 ^ h) * (5 * 2 ^ h) :=
    h1.trans (Nat.mul_le_mul (Nat.mul_le_mul h5 h7) h7)
  refine (Nat.cast_le.mpr h8).trans (le_of_eq ?_)
  push_cast
  rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]
  ring

theorem card_rim {R : ℕ} (hR : 0 < R) {M : ℕ} (hM : 2 ≤ M) {k : Fin 3} (hk : k ≠ 0) :
    (((face k M).filter fun x => (x 0).natAbs ≤ 2 * R).card : ℝ) ≤ 50 * (R * M) := by
  let I : Finset ℤ := Icc (-((M:ℤ)+1)) (M+1)
  let J : Finset ℤ := {(M:ℤ), -((M:ℤ)+1)}
  let K : Finset ℤ := Icc (-(2 * R : ℤ)) (2 * R)
  have hI : I.card ≤ 5 * M := by
    simp only [I, Int.card_Icc]
    omega
  have hJ : J.card ≤ 2 := card_le_two
  have hK : K.card ≤ 5 * R := by
    simp only [K, Int.card_Icc]
    omega
  have h1 (x : Site) (hx : x ∈ (face k M).filter fun x => (x 0).natAbs ≤ 2 * R) :
      x 0 ∈ K ∧ x k ∈ J ∧ ∀ m, x m ∈ I := by
    obtain ⟨h2, h3⟩ := mem_filter.mp hx
    obtain ⟨h4, h5⟩ := mem_filter.mp h2
    refine ⟨mem_Icc.mpr (by omega), by simpa [J] using h5, fun m => ?_⟩
    simpa [I] using mem_box_coord.mp h4 m
  have h6 : ((face k M).filter fun x => (x 0).natAbs ≤ 2 * R).card ≤ 50 * (R * M) := by
    fin_cases k
    · exact absurd rfl hk
    · refine (card_le_product (t := ![K, J, I]) fun x hx m => ?_).trans
        ((Nat.mul_le_mul (Nat.mul_le_mul hK hJ) hI).trans_eq (by ring))
      fin_cases m
      · exact (h1 x hx).1
      · exact (h1 x hx).2.1
      · exact (h1 x hx).2.2 2
    · refine (card_le_product (t := ![K, I, J]) fun x hx m => ?_).trans
        ((Nat.mul_le_mul (Nat.mul_le_mul hK hI) hJ).trans_eq (by ring))
      fin_cases m
      · exact (h1 x hx).1
      · exact (h1 x hx).2.2 1
      · exact (h1 x hx).2.1
  exact_mod_cast h6

/-- A function on the strip outside a ball, summed shell by shell. -/
theorem strip_sum {R n : ℕ} (hR : 0 < R) {g : Site → ℝ} {a : ℕ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hs : ∀ x, g x ≠ 0 → (x 0).natAbs ≤ 2 * R ∧ 2 ^ n ≤ rad x)
    (hb : ∀ h x, n ≤ h → x ∈ shell h → g x ≤ 1 / 2 * (a h / 8 ^ h)) (ha : ∀ h, 0 ≤ a h)
    (hsum : Summable fun h => a h / 2 ^ h) (S : Finset Site) :
    ∑ x ∈ S, g x ≤ 125 / 2 * ∑' h, R * a (h + n) / 2 ^ (h + n) := by
  classical
  let c : ℕ → ℝ := fun h => 125 / 2 * (R * a h / 2 ^ h)
  let b : ℕ → ℝ := fun h => if n ≤ h then c h else 0
  have hc (h : ℕ) : 0 ≤ c h := by
    have := ha h
    positivity
  have hcs : Summable c := ((hsum.mul_left (R:ℝ)).mul_left (125 / 2)).congr fun h => by
    simp only [c]
    ring
  have hbs : Summable b := by
    refine hcs.of_nonneg_of_le (fun h => ?_) fun h => ?_ <;> simp only [b] <;> split_ifs
    · exact hc h
    · exact le_rfl
    · exact le_rfl
    · exact hc h
  have h0 : g 0 = 0 := by
    by_contra h
    have := (hs 0 h).2
    rw [Radial.rad_zero] at this
    exact absurd this (by simp)
  have hshell (h : ℕ) : ∑ x ∈ shell h, g x ≤ b h := by
    simp only [b]
    split_ifs with hn
    · rw [← sum_filter_of_ne (p := fun x => (x 0).natAbs ≤ 2 * R) fun x _ hx => (hs x hx).1]
      refine (sum_le_card_nsmul _ _ _ fun x hx => hb h x hn (mem_filter.mp hx).1).trans ?_
      rw [nsmul_eq_mul]
      have h1 : 0 ≤ 1 / 2 * (a h / 8 ^ h) := by
        have := ha h
        positivity
      refine (mul_le_mul_of_nonneg_right (card_strip hR h) h1).trans (le_of_eq ?_)
      simp only [c]
      rw [show (8:ℝ) = 4 * 2 by norm_num, mul_pow]
      field_simp
    · refine (sum_eq_zero fun x hx => ?_).le
      by_contra h1
      have h2 := (mem_shell.mp hx).2
      have h3 := Nat.pow_le_pow_right (n := 2) two_pos (show h + 1 ≤ n by omega)
      have h4 := (hs x h1).2
      omega
  obtain ⟨h1, h2⟩ := shell_sum hg h0 hbs hshell
  refine (h1.sum_le_tsum S fun x _ => hg x).trans (h2.trans (le_of_eq ?_))
  rw [← hbs.sum_add_tsum_nat_add n, sum_eq_zero, zero_add, ← tsum_mul_left]
  · exact tsum_congr fun h => by simp only [b, c, ite_eq_left (Nat.le_add_left n h)]
  · intro h hh
    simp only [b, ite_eq_right (not_le.mpr (mem_range.mp hh))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
