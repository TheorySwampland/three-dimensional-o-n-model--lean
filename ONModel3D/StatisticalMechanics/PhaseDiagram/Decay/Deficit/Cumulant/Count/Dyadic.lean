module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Class

/-! The dyadic diameters of the positions in the cube of the record, and the cubes for one label.
For the corollaries of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory
open Model

variable {ι : Type}

/-- All differences are at most twice `L`. -/
def Narrow (L : ℝ) (x : ι → Site) : Prop := ∀ l m c, |(x l c : ℝ) - x m c| ≤ 2 * L

/-- The last dyadic scale `R / 2 ^ k` which bounds the diameter. -/
def level (R : ℕ) (x : ι → Site) : ℕ := by
  classical exact Nat.findGreatest (fun k => Narrow (R / 2 ^ k) x) (Nat.log 2 R)

variable {R : ℕ} {x : ι → Site} {k : ℕ}

theorem level_le (R : ℕ) (x : ι → Site) : level R x ≤ Nat.log 2 R := by
  classical exact Nat.findGreatest_le _

theorem level_spec (hx : ∀ k c, |(x k c : ℝ)| ≤ R) : Narrow (R / 2 ^ level R x) x := by
  classical
  refine Nat.findGreatest_spec (P := fun k => Narrow (R / 2 ^ k) x) (Nat.zero_le _) fun l m c => ?_
  have h1 := abs_le.1 (hx l c)
  have h2 := abs_le.1 (hx m c)
  rw [pow_zero, div_one]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem level_far (h : level R x < Nat.log 2 R) :
    ∃ l m c, (R:ℝ) / 2 ^ level R x < |(x l c : ℝ) - x m c| := by
  classical
  have h1 := Nat.findGreatest_is_greatest (P := fun k => Narrow (R / 2 ^ k) x) (n := Nat.log 2 R)
    (Nat.lt_succ_self (level R x)) h
  simp only [Narrow] at h1
  push Not at h1
  obtain ⟨l, m, c, h2⟩ := h1
  refine ⟨l, m, c, lt_of_eq_of_lt ?_ h2⟩
  rw [Nat.succ_eq_add_one, pow_succ]; field_simp

theorem one_le_scale (hR : 1 ≤ R) (hk : k ≤ Nat.log 2 R) : 1 ≤ (R:ℝ) / 2 ^ k := by
  rw [one_le_div (by positivity)]
  exact_mod_cast (Nat.pow_le_pow_right two_pos hk).trans (Nat.pow_log_le_self 2 (by omega))

theorem last_scale (R : ℕ) : (R:ℝ) / 2 ^ Nat.log 2 R < 2 := by
  have h : (R:ℝ) < 2 ^ (Nat.log 2 R + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two R
  rw [div_lt_iff₀ (by positivity)]
  rw [pow_succ] at h; linarith

/-- The integer side of the cubes at a scale. -/
def side (R k : ℕ) : ℕ := ⌈(R:ℝ) / 2 ^ k⌉₊

/-- The cube which contains a site. -/
def cell (R k : ℕ) (z : Site) : Site := fun c => z c / (side R k : ℤ)

theorem scale_le_side (R k : ℕ) : (R:ℝ) / 2 ^ k ≤ side R k := Nat.le_ceil _

theorem side_le (hR : 1 ≤ R) (hk : k ≤ Nat.log 2 R) : (side R k : ℝ) ≤ 2 * (R / 2 ^ k) := by
  have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (R:ℝ) / 2 ^ k)).le
  have h1 := one_le_scale hR hk
  unfold side; linarith

theorem side_pos (hR : 1 ≤ R) (hk : k ≤ Nat.log 2 R) : 0 < (side R k : ℤ) := by
  have h1 := (one_le_scale hR hk).trans (scale_le_side R k)
  have : (0:ℝ) < side R k := by linarith
  exact_mod_cast this

/-- The cubes which meet the cube of the record. -/
def grid (k : ℕ) : Finset Site := Fintype.piFinset fun _ => Icc (-(2 ^ k : ℤ)) (2 ^ k)

theorem cell_mem (hR : 1 ≤ R) (hk : k ≤ Nat.log 2 R) {z : Site} (hz : ∀ c, |(z c : ℝ)| ≤ R) :
    cell R k z ∈ grid k := by
  refine Fintype.mem_piFinset.2 fun c => mem_Icc.2 ?_
  have h1 := abs_le.1 (hz c)
  have h2 : (R:ℤ) ≤ 2 ^ k * side R k := by
    have h3 := scale_le_side R k
    rw [div_le_iff₀ (by positivity)] at h3
    have : (R:ℝ) ≤ ((2 ^ k * side R k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h3 : -(R:ℤ) ≤ z c := by exact_mod_cast h1.1
  have h4 : z c ≤ (R:ℤ) := by exact_mod_cast h1.2
  have h5 := side_pos hR hk
  constructor
  · change _ ≤ z c / (side R k : ℤ)
    rw [Int.le_ediv_iff_mul_le h5]; nlinarith
  · change z c / (side R k : ℤ) ≤ _
    refine Int.ediv_le_of_le_mul h5 ?_
    linarith

theorem card_grid (k : ℕ) : (#(grid k) : ℝ) ≤ 27 * (2 ^ k) ^ 3 := by
  have hq : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have e : #(grid k) = (2 * 2 ^ k + 1) ^ 3 := by
    rw [grid, Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_fin]
    congr 1; have : (0:ℤ) ≤ 2 ^ k := by positivity
    zify; rw [Int.toNat_of_nonneg (by linarith)]; ring
  rw [e]; push_cast
  calc (2 * (2:ℝ) ^ k + 1) ^ 3 ≤ (3 * 2 ^ k) ^ 3 := by gcongr; linarith
    _ = _ := by ring

/-- The cubes near a site. -/
def around (R k : ℕ) (z : Site) : Finset Site :=
  Fintype.piFinset fun c => Icc (cell R k z c - 2) (cell R k z c + 2)

theorem card_around (R k : ℕ) (z : Site) : #(around R k z) = 125 := by
  rw [around, Fintype.card_piFinset]
  simp only [Int.card_Icc]
  rw [Fin.prod_univ_three]
  have (c : Fin 3) : (cell R k z c + 2 + 1 - (cell R k z c - 2)).toNat = 5 := by omega
  rw [this, this, this]; rfl

theorem cell_around (hR : 1 ≤ R) (hk : k ≤ Nat.log 2 R) {v z : Site}
    (h : ∀ c, |(v c : ℝ) - z c| ≤ 2 * (R / 2 ^ k)) : cell R k v ∈ around R k z := by
  refine Fintype.mem_piFinset.2 fun c => mem_Icc.2 ?_
  have h5 := side_pos hR hk
  have h1 := abs_le.1 (h c)
  have h2 := scale_le_side R k
  have h3 : z c - 2 * side R k ≤ v c := by
    have : (z c : ℝ) - 2 * side R k ≤ v c := by linarith
    exact_mod_cast this
  have h4 : v c ≤ z c + 2 * side R k := by
    have : (v c : ℝ) ≤ z c + 2 * side R k := by linarith
    exact_mod_cast this
  change z c / (side R k : ℤ) - 2 ≤ v c / (side R k : ℤ) ∧ v c / (side R k : ℤ) ≤ z c / (side R k : ℤ) + 2
  constructor
  · have := Int.ediv_le_ediv h5 h3
    rwa [Int.sub_mul_ediv_right _ _ h5.ne'] at this
  · have := Int.ediv_le_ediv h5 h4
    rwa [Int.add_mul_ediv_right _ _ h5.ne'] at this

/-- The bound for the square sum of one cube and one diameter. -/
def share (R : ℕ) (b ρ w u θ : ℝ) (d k : ℕ) : ℝ :=
  (b * (R / (R / 2 ^ k)) ^ ρ) ^ (2 * d) *
    (min 1 (w * R / (R / 2 ^ k)) ^ θ * min 1 (u * R / (R / 2 ^ k)) ^ (1/20000 : ℝ)) *
      (R / 2 ^ k) ^ (3 * d)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- Corollary 1 for one dyadic diameter and one cube for the label `a'`, with an interval for the
label `a`. -/
theorem cell_sum (h : Setting β ν i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ (n₀ : ℕ) (C : ℝ), 1 ≤ n₀ ∧ 1 ≤ C ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ n →
        ∀ (T : Finset ι) (a a' : ι) (t : ℝ) (w u : ℝ), 1 / R ≤ w → 1 / R ≤ u →
          ∀ (k : ℕ) (o : Site) (X : Finset (ι → Site)), (∀ x ∈ X, ∀ k c, |(x k c : ℝ)| ≤ R) →
            (∀ x ∈ X, ∀ k ∉ T, 0 < x k 0 ∧ (x k 0 : ℝ) ≤ w * R) →
              (∀ x ∈ X, t < x a 0 ∧ (x a 0 : ℝ) ≤ t + u * R) →
                (∀ x ∈ X, level R x = k ∧ cell R k (x a') = o) → k ≤ Nat.log 2 R →
                  ∑ x ∈ X, kernel i j ν x ^ 2 ≤ (C * n) ^ (3006 * Fintype.card ι) *
                    share R (double i j ν R) ρ w u (thin ι T) (Fintype.card ι) k := by
  obtain ⟨n₀, C, hn₀, hC, hcl⟩ := class_sum h hρ0 hρ C₀
  refine ⟨max n₀ 2, C, by omega, hC, ?_⟩
  intro n hn R hR hrec ι _ _ h2 hdn T a a' t w u hw hu k o X hbox hlay hband hX hk
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (le_max_right n₀ 2).trans hn
  have h1w : 1 ≤ w * R := by rwa [div_le_iff₀ hR0] at hw
  have h1u : 1 ≤ u * R := by rwa [div_le_iff₀ hR0] at hu
  have hq : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hnar (x) (hx : x ∈ X) : Narrow (R / 2 ^ k) x := by
    have := level_spec (hbox x hx)
    rwa [(hX x hx).1] at this
  refine (hcl n ((le_max_left _ _).trans hn) R hR hrec (R / 2 ^ k) (one_le_scale hR hk)
    (div_le_self hR0.le hq) ι h2 hdn T a ![0, t] (w * R) (u * R) h1w h1u
    (fun c => o c * side R k) X (fun x hx l c => ?_) (fun x hx l hl => ?_) (fun x hx => ?_)
    fun hL x hx => ?_).trans_eq (by rw [share]; ring)
  · obtain ⟨-, rfl⟩ := hX x hx
    have h1 := abs_le.1 (hnar x hx l a' c)
    have h2 := Int.emod_nonneg (x a' c) (side_pos hR hk).ne'
    have h3 := Int.emod_lt_of_pos (x a' c) (side_pos hR hk)
    have h5 : x a' c / (side R k : ℤ) * side R k + x a' c % (side R k : ℤ) = x a' c := by
      rw [mul_comm]; exact Int.mul_ediv_add_emod _ _
    have h6 := side_le hR hk
    have e : (x a' c : ℝ) - ((x a' c / (side R k : ℤ) * side R k : ℤ) : ℝ) =
        ((x a' c % (side R k : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_sub]; congr 1; linarith
    have h7 : (0:ℝ) ≤ ((x a' c % (side R k : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
    have h8 : ((x a' c % (side R k : ℤ) : ℤ) : ℝ) ≤ side R k := by exact_mod_cast h3.le
    change |(x l c : ℝ) - ((x a' c / (side R k : ℤ) * side R k : ℤ) : ℝ)| ≤ _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simpa using hlay x hx l hl
  · simpa using hband x hx
  · have hlt : level R x < Nat.log 2 R := by
      rw [(hX x hx).1]
      refine lt_of_le_of_ne hk fun e => ?_
      have h1 := last_scale R
      rw [← e] at h1
      have h2 : (2:ℝ) ≤ (n:ℝ) ^ 20 := hn2.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have := level_far hlt
    rwa [(hX x hx).1] at this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
