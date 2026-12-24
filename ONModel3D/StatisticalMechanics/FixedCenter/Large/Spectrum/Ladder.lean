module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Coefficient
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Frequencies of square waves with varying half periods. For a fixed
harmonic the frequencies are separated by the inverse square of the scale,
and the relevant harmonics of the layers are counted by their size,
center/predict.md, lines 56–74. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

/-- The harmonic `h` of a cycle with `2 * k` sites. -/
def rung (h k : ℕ) : ℝ := Real.pi * h / k

theorem rung_nonneg (h k : ℕ) : 0 ≤ rung h k := by
  have := Real.pi_pos
  unfold rung
  positivity

theorem rung_le_pi {h k : ℕ} (hk : 0 < k) (hh : h ≤ k) : rung h k ≤ Real.pi := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [rung,div_le_iff₀ hk']
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) Real.pi_pos.le

theorem rung_gap {h a r s : ℕ} (ha : 0 < a) (hr : r ∈ Finset.Ico a (2*a))
    (hs : s ∈ Finset.Ico a (2*a)) :
    Real.pi * h / (4 * a^2) * |(r:ℝ) - s| ≤ |rung h r - rung h s| := by
  obtain ⟨hr1,hr2⟩ := Finset.mem_Ico.mp hr
  obtain ⟨hs1,hs2⟩ := Finset.mem_Ico.mp hs
  have hp := Real.pi_pos
  have r0 : (0:ℝ) < r := Nat.cast_pos.mpr (ha.trans_le hr1)
  have s0 : (0:ℝ) < s := Nat.cast_pos.mpr (ha.trans_le hs1)
  have ha0 : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hr2' : (r:ℝ) ≤ 2 * a := by exact_mod_cast hr2.le
  have hs2' : (s:ℝ) ≤ 2 * a := by exact_mod_cast hs2.le
  have he : rung h r - rung h s = Real.pi * h / (r * s) * (s - r) := by
    unfold rung
    field_simp
  have hq : 0 ≤ Real.pi * h / (r * s) := by positivity
  rw [he,abs_mul,abs_of_nonneg hq,abs_sub_comm (s:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith

theorem abs_rung_sub_le {h r s : ℕ} (hr0 : 0 < r) (hs0 : 0 < s) (hr : h ≤ r) (hs : h ≤ s) :
    |rung h r - rung h s| ≤ Real.pi := by
  have h1 := rung_le_pi hr0 hr
  have h2 := rung_le_pi hs0 hs
  exact abs_le.mpr ⟨by linarith only [rung_nonneg h r,h2],by linarith only [rung_nonneg h s,h1]⟩

/-- A sign carried by a Boolean. -/
def sgn (b : Bool) : ℝ := bif b then -1 else 1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem inv_gap_le {h a : ℕ} (hh : 0 < h) (ha : 0 < a) :
    1 / (Real.pi * h / (4 * a^2)) ≤ 2 * a^2 / h := by
  have hp := Real.pi_gt_three
  have h1 : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have h2 : (0:ℝ) < a := Nat.cast_pos.mpr ha
  rw [one_div_div,div_le_div_iff₀ (by positivity) h1]
  nlinarith [mul_pos (mul_pos h1 (pow_pos h2 2)) (sub_pos.mpr hp)]

/-- The sum over the scale for one harmonic. -/
theorem ladder {a h : ℕ} (ha : 0 < a) (hh : 0 < h) (b : Bool) (R : Finset ℕ)
    (hR : R ⊆ Finset.Ico a (2*a)) (hle : ∀ r ∈ R, ∀ s ∈ R, |rung h r - rung h s| ≤ Real.pi)
    (V : ℤ → ℂ) (y : ℤ) (w : ℕ) :
    ∑ r ∈ R, ‖∑ s ∈ Finset.Ico y (y+w), V s * phase (s * (sgn b * rung h r))‖^2 ≤
      84 * (2 * w + 2 * a^2 / h + 2) * ∑ s ∈ Finset.Ico y (y+w), ‖V s‖^2 := by
  have hp := Real.pi_pos
  have h1 : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have h2 : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have he (r s : ℕ) : |sgn b * rung h r - sgn b * rung h s| = |rung h r - rung h s| := by
    rw [← mul_sub,abs_mul,abs_sgn,one_mul]
  have hs := sieve (R := R) (θ := fun r => sgn b * rung h r)
    (δ := Real.pi * h / (4 * a^2)) (by positivity)
    (fun r hr s hs => by rw [he]; exact rung_gap ha (hR hr) (hR hs))
    (fun r hr s hs => by rw [he]; exact hle r hr s hs) V y w
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith only [inv_gap_le hh ha]

/-- The harmonics of the layers close to half of the harmonic of a wave. -/
def Close (h L K J : ℕ) : Prop := K * h ≤ 4 * L * J ∧ 4 * L * J ≤ 3 * K * h

instance (h L K J : ℕ) : Decidable (Close h L K J) := inferInstanceAs (Decidable (_ ∧ _))

theorem ladder_layer {a b h L : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (hL : a ≤ L) (hhL : h ≤ L) (e : Bool) (M : ℕ) (V : ℤ → ℂ) (y : ℤ) (w : ℕ) :
    ∑ K ∈ Finset.Ico b (2*b), ∑ J ∈ (Finset.Icc 1 M).filter (Close h L K),
      ‖∑ s ∈ Finset.Ico y (y+w), V s * phase (s * (sgn e * rung J K))‖^2 ≤
        84 * ((2 * w + 2) * (2 * b * h / a + 1) + 14 * b^2) *
          ∑ s ∈ Finset.Ico y (y+w), ‖V s‖^2 := by
  classical
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hLa : (a:ℝ) ≤ L := Nat.cast_le.mpr hL
  have hL0 : (0:ℝ) < L := ha'.trans_le hLa
  let E := ∑ s ∈ Finset.Ico y (y+w), ‖V s‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let S := (Finset.Icc 1 M).filter fun J => b * h ≤ 4 * L * J ∧ 4 * L * J ≤ 6 * b * h
  let R (J : ℕ) := (Finset.Ico b (2*b)).filter fun K => Close h L K J
  have hswap : ∑ K ∈ Finset.Ico b (2*b), ∑ J ∈ (Finset.Icc 1 M).filter (Close h L K),
      ‖∑ s ∈ Finset.Ico y (y+w), V s * phase (s * (sgn e * rung J K))‖^2 =
      ∑ J ∈ S, ∑ K ∈ R J,
        ‖∑ s ∈ Finset.Ico y (y+w), V s * phase (s * (sgn e * rung J K))‖^2 := by
    refine Finset.sum_comm' fun K J => ?_
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨h3,h4,h5⟩ := Finset.mem_filter.mp h2
      obtain ⟨h6,h7⟩ := Finset.mem_Ico.mp h1
      refine ⟨Finset.mem_filter.mpr ⟨h1,h4,h5⟩,Finset.mem_filter.mpr
        ⟨h3,(Nat.mul_le_mul_right h h6).trans h4,h5.trans (Nat.mul_le_mul_right h (by omega))⟩⟩
    · rintro ⟨h1,h2⟩
      obtain ⟨h3,h4⟩ := Finset.mem_filter.mp h1
      exact ⟨h3,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1,h4⟩⟩
  rw [hswap]
  have hJ (J : ℕ) (hJS : J ∈ S) : ∑ K ∈ R J,
      ‖∑ s ∈ Finset.Ico y (y+w), V s * phase (s * (sgn e * rung J K))‖^2 ≤
        84 * (2 * w + 2 * b^2 / J + 2) * E := by
    obtain ⟨h1,-⟩ := Finset.mem_filter.mp hJS
    have hJ0 : 0 < J := (Finset.mem_Icc.mp h1).1
    refine ladder hb hJ0 e (R J) (Finset.filter_subset _ _) (fun r hr s hs => ?_) V y w
    have hc {K : ℕ} (hK : K ∈ R J) : 0 < K ∧ J ≤ K := by
      obtain ⟨h2,h3⟩ := Finset.mem_filter.mp hK
      have h4 := (Finset.mem_Ico.mp h2).1
      refine ⟨by omega,?_⟩
      by_contra hn
      have h5 : 4 * L * J ≤ 3 * K * h := h3.2
      have h6 : 3 * K * h ≤ 3 * K * L := Nat.mul_le_mul_left _ hhL
      have h7 : L * K < L * J := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have e1 : 4 * L * J = 4 * (L * J) := by ring
      have e2 : 3 * K * L = 3 * (L * K) := by ring
      omega
    exact abs_rung_sub_le (hc hr).1 (hc hs).1 (hc hr).2 (hc hs).2
  refine (Finset.sum_le_sum hJ).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hE
  let X : ℝ := b * h / (4 * L)
  have hX : 0 < X := by positivity
  have hmem {J : ℕ} (hJS : J ∈ S) : (1:ℝ) ≤ J ∧ X ≤ J ∧ (J:ℝ) ≤ 6 * X := by
    obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hJS
    have h2' : (b:ℝ) * h ≤ 4 * L * J := by exact_mod_cast h2
    have h3' : (4:ℝ) * L * J ≤ 6 * b * h := by exact_mod_cast h3
    refine ⟨by exact_mod_cast (Finset.mem_Icc.mp h1).1,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith only [h2']
    · have : 6 * X = 6 * b * h / (4 * L) := by simp only [X]; ring
      rw [this,le_div_iff₀ (by positivity)]
      linarith only [h3']
  have hcard : (S.card : ℝ) ≤ 6 * X := by
    have h1 : S ⊆ Finset.Icc 1 ⌊6 * X⌋₊ := fun J hJS => by
      obtain ⟨h1,-,h3⟩ := hmem hJS
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1,Nat.le_floor h3⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h2
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  have hinv : ∑ J ∈ S, 1 / (J:ℝ) ≤ 6 := by
    have h1 (J : ℕ) (hJS : J ∈ S) : 1 / (J:ℝ) ≤ 1 / X :=
      one_div_le_one_div_of_le hX (hmem hJS).2.1
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul,mul_one_div,div_le_iff₀ hX]
    exact hcard
  have hXa : 6 * X ≤ 2 * b * h / a := by
    have h1 : 6 * X = 3 / 2 * (b * h) / L := by
      simp only [X]
      field_simp
      ring
    rw [h1,div_le_div_iff₀ hL0 ha']
    have h2 := mul_le_mul_of_nonneg_left hLa (show (0:ℝ) ≤ b * h by positivity)
    nlinarith [show (0:ℝ) ≤ b * h * L by positivity]
  have hs : ∑ J ∈ S, 84 * (2 * (w:ℝ) + 2 * (b:ℝ)^2 / (J:ℝ) + 2) =
      84 * ((2 * w + 2) * S.card + 2 * b^2 * ∑ J ∈ S, 1 / (J:ℝ)) := by
    rw [Finset.mul_sum,← Finset.mul_sum]
    congr 1
    rw [mul_comm (2 * (w:ℝ) + 2),← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun J _ => by ring
  rw [hs]
  have h1 := mul_le_mul_of_nonneg_left (hcard.trans hXa) (show (0:ℝ) ≤ 2 * w + 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hinv (show (0:ℝ) ≤ 2 * b^2 by positivity)
  have h3 : (0:ℝ) ≤ b^2 := by positivity
  have h4 : (0:ℝ) ≤ 2 * w + 2 := by positivity
  linarith only [h1,h2,h3,h4]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
