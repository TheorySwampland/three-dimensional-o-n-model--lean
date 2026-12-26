module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Thin

/-! Partitioning a lattice box into parallel bands. The bands widened by one neighbour on each
side have overlap at most three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter Finset
open scoped Classical

/-- Index of the band containing the site. -/
def band (a : Fin 3) (W : ℕ) (x : Site) : ℤ := x a / (W : ℤ)

/-- Indicator of the central band. -/
def narrow (a : Fin 3) (W : ℕ) (t : ℤ) (x : Site) : ℝ := if band a W x = t then 1 else 0

/-- Indicator of a band together with the two adjacent bands. -/
def wide (a : Fin 3) (W : ℕ) (t : ℤ) (x : Site) : ℝ :=
  if t ∈ Icc (band a W x - 1) (band a W x + 1) then 1 else 0

theorem wide_sum (a : Fin 3) (W : ℕ) (T : Finset ℤ) (x : Site) :
    ∑ t ∈ T, |wide a W t x| ≤ 3 := by
  let s := Icc (band a W x - 1) (band a W x + 1)
  have hs : s.card = 3 := by unfold s; rw [Int.card_Icc]; omega
  have he (t : ℤ) : |wide a W t x| = if t ∈ s then (1 : ℝ) else 0 := by
    unfold wide s
    split_ifs <;> simp
  simp only [he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h1 : T.filter (· ∈ s) ⊆ s := fun t ht => (mem_filter.mp ht).2
  exact_mod_cast (card_le_card h1).trans_eq hs

theorem wide_of_near {a : Fin 3} {W : ℕ} (hW : 0 < W) {x y : Site}
    (hxy : |(x a : ℝ) - y a| ≤ W) : wide a W (band a W x) y = 1 := by
  have hW' : 0 < (W : ℤ) := by exact_mod_cast hW
  have hxy' : |x a - y a| ≤ (W : ℤ) := by exact_mod_cast hxy
  rw [abs_le] at hxy'
  have h1 (u v : ℤ) (hu : u - v ≤ W) : u / W ≤ v / W + 1 := by
    have h2 := Int.lt_ediv_add_one_mul_self v hW'
    rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hW', add_mul, one_mul]
    omega
  rw [wide, ite_eq_left]
  exact mem_Icc.mpr ⟨sub_le_iff_le_add.mpr (h1 _ _ (by omega)), h1 _ _ (by omega)⟩

theorem band_card (a : Fin 3) {W : ℕ} (hW : 0 < W) (t : ℤ) (X : ℕ) :
    ((box X).filter fun x => band a W x = t).card ≤ W * (2 * X + 1) ^ 2 := by
  let Q (b : Fin 3) := if b = a then Ico (t * W) (t * W + W) else Icc (-(X : ℤ)) X
  have hq : (box X).filter (fun x => band a W x = t) ⊆ Fintype.piFinset Q := by
    intro x hx
    obtain ⟨hx, ht⟩ := mem_filter.mp hx
    refine Fintype.mem_piFinset.mpr fun b => ?_
    unfold Q
    by_cases hb : b = a
    · rw [hb, ite_eq_left rfl, mem_Ico]
      exact (Int.ediv_eq_iff_of_pos (by exact_mod_cast hW : (0 : ℤ) < W)).mp ht
    · rw [ite_eq_right hb]
      exact Fintype.mem_piFinset.mp hx b
  have hW' : (Ico (t * (W : ℤ)) (t * W + W)).card = W := by rw [Int.card_Ico]; omega
  have hX : (Icc (-(X : ℤ)) X).card = 2 * X + 1 := by rw [Int.card_Icc]; omega
  refine (card_le_card hq).trans_eq ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  fin_cases a <;> simp [Q, hW', hX] <;> ring

theorem band_small (L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ R : ℕ in atTop, ∃ W : ℕ, 0 < W ∧ κ * R ≤ W ∧
      ∀ (a : Fin 3) (t : ℤ), (((box (L * R)).filter fun x => band a W x = t).card : ℝ) ≤
        η * R ^ 3 := by
  let κ := η / (2 * (2 * L + 1) ^ 2)
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨R₀, hr⟩ := exists_nat_ge (1 / κ)
  refine ⟨κ, hk, ?_⟩
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop 1] with R h1 h2
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast h2
  have h3 : 1 ≤ κ * R := (div_le_iff₀' hk).mp (hr.trans (by exact_mod_cast h1))
  let W := ⌈κ * R⌉₊
  have h4 : κ * R ≤ W := Nat.le_ceil _
  have hW : 0 < W := by exact_mod_cast h3.trans h4
  have h5 : (W : ℝ) ≤ 2 * κ * R := by
    have : (W : ℝ) < κ * R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨W, hW, h4, fun a t => ?_⟩
  refine ((Nat.cast_le (α := ℝ)).mpr (band_card a hW t (L * R))).trans ?_
  push_cast
  have h6 : 2 * ((L : ℝ) * R) + 1 ≤ (2 * L + 1) * R := by linarith
  refine (mul_le_mul h5 (pow_le_pow_left₀ (by positivity) h6 2) (by positivity)
    (by positivity)).trans_eq ?_
  unfold κ
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
