module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Ladder

/-! The transform of a function on a box at the frequencies of the folded
tables, summed over the three half periods. Each period is averaged in its
own coordinate, center/frequency.md, lines 40–62, and center/predict.md,
lines 56–74. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

variable {l k w : ℕ}

/-- The harmonics up to twice the scale. -/
def rungs (l : ℕ) : Finset ℕ := Finset.Icc 1 (2*l)

/-- The half periods at one scale which are not below a harmonic. -/
def scales (l h : ℕ) : Finset ℕ := (Finset.Ico l (2*l)).filter fun L => h ≤ L

theorem sum_rungs_sq (l : ℕ) : ∑ h ∈ rungs l, ((h:ℝ)^2)⁻¹ ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (2*l+1)
  rw [Nat.cast_zero,zero_add,div_one] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [rungs,Finset.mem_Icc,Finset.mem_Ioo]
  omega

theorem sum_rungs_cube (l : ℕ) : ∑ h ∈ rungs l, ((h:ℝ)^2)⁻¹ * (h:ℝ)⁻¹ ≤ 2 := by
  refine le_trans (Finset.sum_le_sum fun h hh => ?_) (sum_rungs_sq l)
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (Finset.mem_Icc.mp hh).1
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1)

theorem sum_rungs_inv (l : ℕ) : ∑ h ∈ rungs l, (h:ℝ)⁻¹ ≤ 1 + Real.log (2*l) := by
  have h := harmonic_le_one_add_log (2*l)
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

theorem scales_subset (l h : ℕ) : scales l h ⊆ Finset.Ico l (2*l) := Finset.filter_subset _ _

theorem scales_gap (hl : 0 < l) (h : ℕ) :
    ∀ r ∈ scales l h, ∀ s ∈ scales l h, |rung h r - rung h s| ≤ Real.pi := fun r hr s hs => by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
  obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hs
  exact abs_rung_sub_le (hl.trans_le (Finset.mem_Ico.mp h1).1)
    (hl.trans_le (Finset.mem_Ico.mp h3).1) h2 h4

/-- The sum over the period of one wave and all its harmonics. -/
theorem sum_scales (hl : 0 < l) (hw : w + 1 ≤ l^2) (V : ℤ → ℂ) (y : ℤ) :
    ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * ∑ L ∈ scales l h,
      ‖∑ s ∈ Finset.Ico y (y+w), V s * phase (s * (sgn e * rung h L))‖^2 ≤
        1344 * l^2 * ∑ s ∈ Finset.Ico y (y+w), ‖V s‖^2 := by
  let E := ∑ s ∈ Finset.Ico y (y+w), ‖V s‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw' : (w:ℝ) + 1 ≤ l^2 := by exact_mod_cast hw
  have h1 (h : ℕ) (hh : h ∈ rungs l) : ∑ e : Bool, ((h:ℝ)^2)⁻¹ * ∑ L ∈ scales l h,
      ‖∑ s ∈ Finset.Ico y (y+w), V s * phase (s * (sgn e * rung h L))‖^2 ≤
        (336 * l^2 * ((h:ℝ)^2)⁻¹ + 336 * l^2 * (((h:ℝ)^2)⁻¹ * (h:ℝ)⁻¹)) * E := by
    have hh0 : 0 < h := (Finset.mem_Icc.mp hh).1
    have h2 (e : Bool) := mul_le_mul_of_nonneg_left (ladder hl hh0 e (scales l h)
      (scales_subset l h) (scales_gap hl h) V y w) (show (0:ℝ) ≤ ((h:ℝ)^2)⁻¹ by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => h2 e).trans ?_
    rw [Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    have h3 : (0:ℝ) ≤ ((h:ℝ)^2)⁻¹ * E := by positivity
    have h4 : 2 * (((h:ℝ)^2)⁻¹ * (84 * (2 * w + 2 * l^2 / h + 2) * E)) =
        336 * (w + 1) * (((h:ℝ)^2)⁻¹ * E) + 336 * l^2 * (((h:ℝ)^2)⁻¹ * (h:ℝ)⁻¹) * E := by
      rw [div_eq_mul_inv]
      ring
    have h5 := mul_le_mul_of_nonneg_right hw' h3
    change 2 * (((h:ℝ)^2)⁻¹ * (84 * (2 * w + 2 * l^2 / h + 2) * E)) ≤ _
    rw [h4]
    linarith only [h5]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ hE
  have h2 := mul_le_mul_of_nonneg_left (sum_rungs_sq l) (show (0:ℝ) ≤ 336 * l^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (sum_rungs_cube l) (show (0:ℝ) ≤ 336 * l^2 by positivity)
  linarith only [h2,h3]

/-- The sum over the period of the wave which carries the layers, and over
the thickness of the layers. -/
theorem sum_layers (hl : 0 < l) (hk : 0 < k) (hlk : l ≤ k) (hw : w + 1 ≤ l^2) (M : ℕ)
    (V : ℤ → ℤ → ℂ) (a b : ℤ) :
    ∑ h ∈ rungs l, ∑ e : Bool, ((h:ℝ)^2)⁻¹ * ∑ L ∈ scales l h, ∑ K ∈ Finset.Ico k (2*k),
      ∑ J ∈ (Finset.Icc 1 M).filter (Close h L K),
        ‖∑ n ∈ Finset.Ico a (a + (2*w : ℕ)), ∑ s ∈ Finset.Ico b (b+w), V n s *
          (phase (s * (sgn e * rung h L)) *
            phase (n * (sgn e * rung J K - sgn e * rung h L / 2)))‖^2 ≤
        1467648 * k^2 * l^2 * (1 + Real.log (2*l)) *
          ∑ n ∈ Finset.Ico a (a + (2*w : ℕ)), ∑ s ∈ Finset.Ico b (b+w), ‖V n s‖^2 := by
  let N := Finset.Ico a (a + (2*w : ℕ))
  let E := ∑ n ∈ N, ∑ s ∈ Finset.Ico b (b+w), ‖V n s‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlk' : (l:ℝ) ≤ k := by exact_mod_cast hlk
  have hw' : (w:ℝ) + 1 ≤ l^2 := by exact_mod_cast hw
  have hwk : (w:ℝ) + 1 ≤ l * k := hw'.trans (by nlinarith)
  have h1 (h : ℕ) (hh : h ∈ rungs l) (e : Bool) : ∑ L ∈ scales l h,
      ∑ K ∈ Finset.Ico k (2*k), ∑ J ∈ (Finset.Icc 1 M).filter (Close h L K),
        ‖∑ n ∈ N, ∑ s ∈ Finset.Ico b (b+w), V n s * (phase (s * (sgn e * rung h L)) *
          phase (n * (sgn e * rung J K - sgn e * rung h L / 2)))‖^2 ≤
        733824 * k^2 * l^2 * h * E := by
    have hh0 : 0 < h := (Finset.mem_Icc.mp hh).1
    have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh0
    let F (L : ℕ) (n : ℤ) : ℂ := ∑ s ∈ Finset.Ico b (b+w), V n s * phase (s * (sgn e * rung h L))
    let D : ℝ := 84 * ((2 * (2*w : ℕ) + 2) * (2 * k * h / l + 1) + 14 * k^2)
    have h2 (L : ℕ) (hL : L ∈ scales l h) : ∑ K ∈ Finset.Ico k (2*k),
        ∑ J ∈ (Finset.Icc 1 M).filter (Close h L K),
          ‖∑ n ∈ N, ∑ s ∈ Finset.Ico b (b+w), V n s * (phase (s * (sgn e * rung h L)) *
            phase (n * (sgn e * rung J K - sgn e * rung h L / 2)))‖^2 ≤
          D * ∑ n ∈ N, ‖F L n‖^2 := by
      obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hL
      have h5 := ladder_layer hl hk hh0 (Finset.mem_Ico.mp h3).1 h4 e M
        (fun n => F L n * phase (-(n * (sgn e * rung h L / 2)))) a (2*w)
      have h6 (n : ℤ) : ‖F L n * phase (-(n * (sgn e * rung h L / 2)))‖^2 = ‖F L n‖^2 := by
        rw [norm_mul,norm_phase,mul_one]
      simp only [h6] at h5
      refine le_trans (le_of_eq ?_) h5
      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun J _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc,← phase_add,Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_assoc]
      congr 3
      ring
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum,Finset.sum_comm]
    have h3 (n : ℤ) : ∑ L ∈ scales l h, ‖F L n‖^2 ≤
        84 * (2 * w + 2 * l^2 / h + 2) * ∑ s ∈ Finset.Ico b (b+w), ‖V n s‖^2 :=
      ladder hl hh0 e (scales l h) (scales_subset l h) (scales_gap hl h) (V n) b w
    have hD : 0 ≤ D := by positivity
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h3 n) hD).trans ?_
    rw [← Finset.mul_sum,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hE
    have hl0 : (0:ℝ) < l := by linarith
    have hk0 : (0:ℝ) < k := by linarith
    have hh2 : (0:ℝ) < h := by linarith
    have d1 : D ≤ 84 * (k^2 * (8 * h + 18)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      push_cast
      have h7 : (2 * (2 * (w:ℝ)) + 2) * (2 * k * h / l + 1) ≤ 4 * (l * k) * (2 * k * h / l + 1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hwk]) (by positivity)
      have h8 : 4 * ((l:ℝ) * k) * (2 * k * h / l + 1) = 8 * k^2 * h + 4 * (l * k) := by
        field_simp
        ring
      have h9 : (l:ℝ) * k ≤ k^2 := by nlinarith
      linarith only [h7,h8,h9]
    have d2 : 84 * (2 * (w:ℝ) + 2 * l^2 / h + 2) ≤ 84 * (2 * l^2 * (1 + 1/h)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have : 2 * (l:ℝ)^2 * (1 + 1/h) = 2 * l^2 + 2 * l^2 / h := by ring
      rw [this]
      linarith only [hw']
    refine (mul_le_mul d1 d2 (by positivity) (by positivity)).trans ?_
    have d3 : (8 * (h:ℝ) + 18) * (1 + 1/h) ≤ 52 * h := by
      have h7 : (1:ℝ)/h ≤ 1 := by
        rw [div_le_one hh2]
        exact hh1
      have h8 : (h:ℝ) * (1/h) = 1 := mul_one_div_cancel hh2.ne'
      nlinarith
    have d4 := mul_le_mul_of_nonneg_left d3 (show (0:ℝ) ≤ 14112 * k^2 * l^2 by positivity)
    linarith only [d4]
  have h2 (h : ℕ) (hh : h ∈ rungs l) : ∑ e : Bool, ((h:ℝ)^2)⁻¹ * ∑ L ∈ scales l h,
      ∑ K ∈ Finset.Ico k (2*k), ∑ J ∈ (Finset.Icc 1 M).filter (Close h L K),
        ‖∑ n ∈ N, ∑ s ∈ Finset.Ico b (b+w), V n s * (phase (s * (sgn e * rung h L)) *
          phase (n * (sgn e * rung J K - sgn e * rung h L / 2)))‖^2 ≤
        1467648 * k^2 * l^2 * E * (h:ℝ)⁻¹ := by
    have hh2 : (0:ℝ) < h := Nat.cast_pos.mpr (Finset.mem_Icc.mp hh).1
    refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => mul_le_mul_of_nonneg_left (h1 h hh e)
      (show (0:ℝ) ≤ ((h:ℝ)^2)⁻¹ by positivity)).trans_eq ?_
    rw [Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    field_simp
    ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_rungs_inv l) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
