module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Cumulant

/-! A finite set of normal intervals for the union bound. The grid with k cells
uses intervals of width at most 4/k. The sum of the cubed widths is uniform in R. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset


/-- The grid with `a+1` cells, at all levels up to the lattice scale. -/
abbrev Index (R : ℕ) := Σ a : Fin R, Fin (a.val+1)

namespace Index

variable {R : ℕ} {S : Finset Site}

/-- The relative width of an interval. -/
def width (z : Index R) : ℝ := min 1 (4 / ((z.1.val:ℝ)+1))

/-- Its left endpoint, rounded towards the back. -/
def left (z : Index R) : ℤ := ⌊(z.2.val:ℝ) * R / ((z.1.val:ℝ)+1)⌋

theorem pos (z : Index R) : 0 < width z := by unfold width; positivity

theorem le (z : Index R) : width z ≤ 1 := min_le_left _ _

theorem ge (z : Index R) : 1 / (R:ℝ) ≤ width z := by
  have hr : (z.1.val:ℝ)+1 ≤ R := by exact_mod_cast (show z.1.val + 1 ≤ R from z.1.isLt)
  have h : 1 ≤ (R:ℝ) := by linarith [z.1.val.cast_nonneg (α := ℝ)]
  exact le_min ((div_le_one (by linarith)).mpr h)
    (div_le_div₀ (by norm_num) (by norm_num) (by positivity) hr)

theorem cover (hR : 0 < R) (hs : ∀ x : ↥S, 0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ))
    (t : ℤ) (u : ℝ) (hu : 1/R ≤ u) (hv : u ≤ 1) :
    ∃ z : Index R, band S t u R ⊆ band S (left z) (width z) R ∧ width z ≤ 4*u := by
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hu
  let k := ⌈1/u⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : k ≤ R := (Nat.ceil_le).mpr ((div_le_iff₀ hu₀).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hR').mp hu))
  have hk₀ : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hk₁ : 1 ≤ (k:ℝ)*u := (div_le_iff₀ hu₀).mp (Nat.le_ceil _)
  have hk₂ : (k:ℝ)*u ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/u)).le hu₀.le
    rw [add_mul,div_mul_cancel₀ _ hu₀.ne',one_mul] at h
    exact h.trans (by linarith)
  let a : Fin R := ⟨k-1,by omega⟩
  have ha : a.val+1 = k := Nat.sub_add_cancel hk
  have ha' : (a.val:ℝ)+1 = k := by exact_mod_cast ha
  have hwidth (i : Fin (a.val+1)) : width (R := R) ⟨a,i⟩ ≤ 4*u := by
    simp only [width,ha']
    exact (min_le_right _ _).trans ((div_le_iff₀ hk₀).mpr (by linarith))
  by_cases ht : (t:ℝ) < R
  swap
  · refine ⟨⟨a,0⟩,fun x hx => ?_,hwidth _⟩
    have h : (t:ℝ) < x.val 0 := by exact_mod_cast hx.1
    have h' : (x.val 0:ℝ) ≤ R := by exact_mod_cast (hs x).2
    exact (ht (h.trans_le h')).elim
  let y := max 0 (t:ℝ)
  have hy : 0 ≤ y := le_max_left _ _
  have hy' : y < R := max_lt hR' ht
  let i := ⌊y*k/R⌋₊
  have hi : (i:ℝ) ≤ y*k/R := Nat.floor_le (by positivity)
  have hi' : i < k := by
    have h : (i:ℝ) < k := hi.trans_lt ((div_lt_iff₀ hR').mpr (by
      rw [mul_comm (k:ℝ)]; exact mul_lt_mul_of_pos_right hy' hk₀))
    exact_mod_cast h
  let z : Index R := ⟨a,⟨i,by rwa [ha]⟩⟩
  refine ⟨z,?_,hwidth _⟩
  intro x hx
  have hl : left z = ⌊(i:ℝ)*R/k⌋ := by simp only [left,z,ha']
  have hl₁ : (left z : ℝ) ≤ (i:ℝ)*R/k := by rw [hl]; exact Int.floor_le _
  have hl₂ : (i:ℝ)*R/k < (left z:ℝ)+1 := by rw [hl]; exact Int.lt_floor_add_one _
  have hl₃ : 0 ≤ (left z:ℝ) := by
    rw [hl]
    exact_mod_cast Int.floor_nonneg.mpr (show 0 ≤ (i:ℝ)*R/k by positivity)
  have hx₁ : y < x.val 0 := max_lt (by exact_mod_cast (hs x).1) (by exact_mod_cast hx.1)
  have hx₂ : (x.val 0:ℝ) ≤ y + u*R := hx.2.trans (add_le_add_left (le_max_right _ _) _)
  constructor
  · have h₁ := hl₁.trans ((div_le_iff₀ hk₀).mpr ((le_div_iff₀ hR').mp hi))
    exact_mod_cast h₁.trans_lt hx₁
  have hw : width z = min 1 (4 / (k:ℝ)) := by simp only [width,z,ha']
  rw [hw]
  rcases min_choice (1:ℝ) (4/k) with h | h
  · rw [h,one_mul]
    exact (show (x.val 0:ℝ) ≤ R by exact_mod_cast (hs x).2).trans (le_add_of_nonneg_left hl₃)
  rw [h,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hk₀]
  have h₁ := (div_lt_iff₀ hR').mp (Nat.lt_floor_add_one (y*k/R))
  have h₂ := (div_lt_iff₀ hk₀).mp hl₂
  have h₃ : (k:ℝ) ≤ R := by exact_mod_cast hk'
  nlinarith [mul_le_mul_of_nonneg_right hx₂ hk₀.le,mul_le_mul_of_nonneg_right hk₂ hR'.le]

theorem sum_width (R : ℕ) : ∑ z : Index R, width z ^ 3 ≤ 128 := by
  let g (a : ℕ) : ℝ := 128 / ((a:ℝ)+1)
  have h (a : Fin R) : ∑ i : Fin (a.val+1), width (R := R) ⟨a,i⟩ ^ 3 ≤
      g a.val - g (a.val+1) := by
    simp only [width,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (min_le_right _ _) _) (by positivity)).trans ?_
    unfold g
    rw [Nat.cast_add,Nat.cast_one]
    have ha := Nat.cast_nonneg (α := ℝ) a.val
    field_simp
    linarith
  rw [Fintype.sum_sigma]
  refine (sum_le_sum fun a _ => h a).trans ?_
  rw [← sum_range (f := fun a => g a - g (a+1)),sum_range_sub']
  have h0 : g 0 = 128 := by norm_num [g]
  exact (sub_le_self _ (by unfold g; positivity)).trans_eq h0

end Index

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
