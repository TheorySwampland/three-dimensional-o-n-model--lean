module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Distribution of a single large reading. An interior maximizer is
charged to a full block of consecutive active sites. A maximizer past
an endpoint is charged to that endpoint with geometric decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Real Set

def width (ν : ℝ) : ℕ := ⌈1 / ν⌉₊

def factor : ℝ := (3 * exp 4) ^ 2

def activeCost (b a : ℝ → ℝ) (κ t : ℝ) : ℝ :=
  if fraction κ * a t ≤ b t then a t ^ 2 else 0

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem active_nonneg (b a : ℝ → ℝ) (κ t : ℝ) : 0 ≤ activeCost b a κ t := by
  unfold activeCost
  split
  · exact sq_nonneg _
  · exact le_rfl

variable {b : ℝ → ℝ} {t₀ β ν L R κ B : ℝ} {p r : ℕ}

theorem width_pos (hν : 0 < ν) : 0 < (width ν : ℝ) :=
  (one_div_pos.mpr hν).trans_le (Nat.le_ceil _)

theorem width_bounds (hν : 0 < ν) (hν' : ν ≤ 1) :
    1 ≤ ν * width ν ∧ ν * width ν ≤ 2 := by
  have hm := Nat.ceil_lt_add_one (div_nonneg zero_le_one hν.le)
  have hh := mul_le_mul_of_nonneg_left hm.le hν.le
  rw [mul_add, mul_div_cancel₀ _ hν.ne', mul_one] at hh
  exact ⟨(div_le_iff₀' hν).mp (Nat.le_ceil _), hh.trans (by linarith only [hν'])⟩

/-- A one-sided block suffices. If it would meet the right endpoint
we may charge the reading directly to that endpoint. -/
private theorem block {s : ℝ} (hp : (p : ℝ) ≤ s) (hr : s + width ν ≤ r)
    {l : ℕ} (hl : l ∈ Finset.Ico ⌈s⌉₊ (⌈s⌉₊ + width ν)) :
    l ∈ Finset.Ico p r ∧ |(l : ℝ) - s| ≤ (width ν : ℝ) := by
  obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp hl
  have hs : s ≤ (l : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ha)
  have hle : (l : ℝ) < s + width ν := by
    have h' : (l : ℝ) + 1 ≤ (⌈s⌉₊ : ℝ) + width ν := by exact_mod_cast hb
    linarith only [h', Nat.ceil_lt_add_one ((Nat.cast_nonneg p).trans hp)]
  exact ⟨Finset.mem_Ico.mpr ⟨Nat.cast_le.mp (hp.trans hs), Nat.cast_lt.mp (hle.trans_le hr)⟩,
    by rw [abs_of_nonneg (sub_nonneg.mpr hs)]; linarith only [hle]⟩

/-- A detour by at most twice the peak width costs a fixed factor
before squaring. This is where uniformity in the rate enters. -/
private theorem detour (hν : 0 < ν) (hν' : ν ≤ 1) {j s l : ℝ}
    (hd : |j - l| + |s - l| ≤ |s - j| + 2 * width ν) :
    weight ν s j ≤ exp 4 * weight ν j l * weight ν s l := by
  unfold weight
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hd hν.le, (width_bounds hν hν').2]

private theorem charge (hν : 0 < ν) (hν' : ν ≤ 1) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hB : ∀ s ≥ t₀, b s ≤ B) {j s l : ℝ} (hs : t₀ ≤ s)
    (hread : amplitude b t₀ β ν L R j ≤ 3 * (weight ν s j * b s))
    (hd : |j - l| + |s - l| ≤ |s - j| + 2 * width ν) :
    amplitude b t₀ β ν L R j ^ 2 ≤
      factor * (weight ν j l * exponential b t₀ ν l ^ 2) := by
  have hmul := mul_le_mul_of_nonneg_right (detour hν hν' hd) (hb s hs)
  have hf : weight ν s j * b s ≤ exp 4 * weight ν j l * exponential b t₀ ν l :=
    hmul.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_exponential hν.le hb hB l hs)
        (mul_nonneg (exp_pos _).le (weight_pos _ _ _).le))
  have hle := hread.trans (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 3))
  refine (pow_le_pow_left₀ (amplitude_nonneg hν.le hb hB _ _ _ _) hle 2).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sq_le (weight_pos _ _ _).le (weight_le_one hν.le _ _)) (sq_nonneg _)) factor_pos.le

/-- A reading with amplitude above the smoothing error can be charged
to either endpoint or to an average over active sites of the inner visit. -/
theorem Width.distribute (hw : Width b t₀ β ν L R κ) (hκ : 0 < κ)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (he : Slow β ν L) (hL : L ≤ p) (hR : (r : ℝ) ≤ R)
    {j : ℕ} (hj : j ∈ Finset.Ico p r)
    (hhigh : 2 * sigma β ν L R j < exponential b t₀ ν j) :
    let a := amplitude b t₀ β ν L R
    a j ^ 2 ≤ factor * (weight ν j p * exponential b t₀ ν p ^ 2) ∨
    a j ^ 2 ≤ factor * (weight ν j r * exponential b t₀ ν r ^ 2) ∨
    (width ν : ℝ) * a j ^ 2 ≤ factor *
      ∑ l ∈ Finset.Ico p r, weight ν j l * activeCost b a κ l := by
  let a := amplitude b t₀ β ν L R
  have hjp : (p : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
  have hjr : (j : ℝ) ≤ r := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le
  have hh : exponential b t₀ ν j / 2 < exponential b t₀ ν j :=
    half_lt_self ((mul_pos two_pos (sigma_pos _ _ _ _ _)).trans hhigh)
  obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup hh
  have hmax : exponential b t₀ ν j ≤ 2 * (weight ν s j * b s) :=
    ((div_lt_iff₀' two_pos).mp hs).le
  have hread : a j ≤ 3 * (weight ν s j * b s) := by
    unfold a amplitude
    linarith only [hhigh, hmax]
  have hc {l : ℝ} := charge (l := l) hν hν' hb hB s.property hread
  have hn := width_pos hν
  rcases le_total (s : ℝ) p with hp | hp
  · left
    apply hc
    rw [abs_of_nonneg (sub_nonneg.mpr hjp), abs_of_nonpos (sub_nonpos.mpr hp),
      abs_of_nonpos (sub_nonpos.mpr (hp.trans hjp))]
    linarith only [hn]
  right
  rcases le_total (r : ℝ) ((s : ℝ) + width ν) with hr | hr
  · left
    apply hc
    rw [abs_of_nonpos (sub_nonpos.mpr hjr)]
    rcases le_total (s : ℝ) r with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hr, le_abs_self ((s : ℝ) - j)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hn, le_abs_self ((s : ℝ) - j)]
  right
  have hsl := hL.trans hp
  have hsr := (le_add_of_nonneg_right hn.le).trans (hr.trans hR)
  obtain ⟨hm, hσ⟩ := exposure hν.le hb hB he hsl (hL.trans hjp) hmax hhigh.le
  let I := Finset.Ico ⌈(s : ℝ)⌉₊ (⌈(s : ℝ)⌉₊ + width ν)
  have hcard : I.card = width ν := by simp [I]
  let g (l : ℕ) := weight ν j l * activeCost b a κ l
  have hsub : I ⊆ Finset.Ico p r := fun _ hl => (block hp hr hl).1
  have hsum : ∑ l ∈ I, g l ≤ ∑ l ∈ Finset.Ico p r, g l :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      mul_nonneg (weight_pos _ _ _).le (active_nonneg _ _ _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum factor_pos.le)
  rw [Finset.mul_sum, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨hmem, hd⟩ := block hp hr hl
  have hlt := hL.trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hmem).1)
  have hact := hw.active hκ hν hν' hb hB he ⟨hsl, hsr⟩ hlt hm hσ hd
  have hd' := abs_sub_le (j : ℝ) (s : ℝ) l
  rw [abs_sub_comm (j : ℝ) (s : ℝ)] at hd'
  rw [abs_sub_comm] at hd
  unfold g activeCost
  rw [ite_eq_left hact]
  exact (hc (l := l) (by linarith only [hd, hd'])).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exponential_nonneg hν.le hb hB _)
        (le_add_of_nonneg_right (sigma_pos _ _ _ _ _).le) _) (weight_pos _ _ _).le) factor_pos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
