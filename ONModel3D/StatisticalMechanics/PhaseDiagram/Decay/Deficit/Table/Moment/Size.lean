module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Sample

/-! Moments of the parts of the overlap and the mean of the truncation error,
non-gaussianity/positive/polynomial.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open MeasureTheory

variable {S α β : Type} [MeasurableSpace S] [Fintype α] [Fintype β]
  (ν : Measure S) [IsProbabilityMeasure ν] {u : S → α → ℝ} {F : S → β → ℝ} {h : S → ℝ}

omit [Fintype α] in
theorem integral_dev (hu : ∀ a, Bounded fun s => u s a) (a : α) : ∫ s, dev ν u s a ∂ν = 0 := by
  simp only [dev]
  rw [integral_sub ((hu a).integrable ν) (integrable_const _)]
  simp [mean]

/-- The mean of the overlap over the second sample. -/
theorem integral_overlap_right (hu : ∀ a, Bounded fun s => u s a) (hh : Bounded h) (s : S) :
    ∫ s', overlap u h (s, s') ∂ν = side ν u h s + center ν u h := by
  have b1 : Bounded fun s' => ∑ a, u s a * u s' a := Bounded.sum _ fun a => (hu a).const_mul _
  have e : ∫ s', ∑ a, u s a * u s' a ∂ν = ∑ a, u s a * mean ν u a := by
    rw [integral_finsetSum _ fun a _ => ((hu a).const_mul _).integrable _]
    exact sum_congr rfl fun a _ => integral_const_mul _ _
  simp only [overlap]
  rw [integral_add ((b1.add (.const _)).integrable _) (hh.integrable _),
    integral_add (b1.integrable _) (integrable_const _), e]
  simp only [integral_const, probReal_univ, one_smul, side, center]
  have : ∑ a, u s a * mean ν u a = ∑ a, mean ν u a * dev ν u s a + ∑ a, mean ν u a ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => by unfold dev; ring
  rw [this]; ring

theorem integral_side (hu : ∀ a, Bounded fun s => u s a) (hh : Bounded h) :
    ∫ s, side ν u h s ∂ν = 0 := by
  simp only [side]
  rw [integral_add ((Bounded.sum _ fun a => (dev_bounded hu a).const_mul _).integrable _)
    ((hh.sub (.const _)).integrable _), integral_finsetSum _ fun a _ =>
      ((dev_bounded hu a).const_mul _).integrable _, integral_sub (hh.integrable _)
      (integrable_const _)]
  simp [integral_const_mul, integral_dev ν hu]

theorem integral_overlap (hu : ∀ a, Bounded fun s => u s a) (hh : Bounded h) :
    ∫ z, overlap u h z ∂ν.prod ν = center ν u h := by
  rw [integral_prod _ ((overlap_bounded hu hh).integrable _)]
  simp_rw [integral_overlap_right ν hu hh]
  rw [integral_add ((side_bounded hu hh).integrable _) (integrable_const _),
    integral_side ν hu hh]
  simp

/-- The moments of the parts of the overlap are controlled by its own moments. -/
theorem integral_size_pow_le (hu : ∀ a, Bounded fun s => u s a) (hh : Bounded h) (q : ℕ) :
    ∫ z, size ν u h z ^ q ∂ν.prod ν ≤ 11 ^ q * ∫ z, |overlap u h z| ^ q ∂ν.prod ν := by
  have hR := overlap_bounded hu hh
  let r : S → ℝ := fun s => ∫ s', |overlap u h (s, s')| ∂ν
  set m : ℝ := ∫ z, |overlap u h z| ∂ν.prod ν
  set J : ℝ := ∫ z, |overlap u h z| ^ q ∂ν.prod ν
  have r0 (s) : 0 ≤ r s := integral_nonneg fun _ => abs_nonneg _
  have m0 : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  have section_ (s : S) : Bounded fun s' => overlap u h (s, s') := hR.comp measurable_prodMk_left
  have hr : Bounded r := by
    have := hR.abs.kernel (ProbabilityTheory.Kernel.const S ν)
    simpa only [ProbabilityTheory.Kernel.const_apply] using this
  have c1 : |center ν u h| ≤ m := by
    rw [← integral_overlap ν hu hh]; exact abs_integral_le_integral_abs
  have s1 (s) : |side ν u h s| ≤ r s + m := by
    have e := integral_overlap_right ν hu hh s
    have : side ν u h s = ∫ s', overlap u h (s, s') ∂ν - center ν u h := by rw [e]; ring
    rw [this]
    exact (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs c1)
  have point (z : S × S) : size ν u h z ^ q ≤ 11 ^ q * (1 / 11 * |overlap u h z| ^ q +
      2 / 11 * r z.1 ^ q + 2 / 11 * r z.2 ^ q + 6 / 11 * m ^ q) := by
    have e : cross ν u z = overlap u h z - side ν u h z.1 - side ν u h z.2 - center ν u h := by
      rw [overlap_split ν]; ring
    have t1 : |cross ν u z| ≤ |overlap u h z| + |side ν u h z.1| + |side ν u h z.2| +
        |center ν u h| := by
      rw [e]
      exact (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans
        (add_le_add_left (abs_sub _ _) _)) _)
    have le : size ν u h z ≤ |overlap u h z| + 2 * r z.1 + 2 * r z.2 + 6 * m := by
      have := s1 z.1; have := s1 z.2
      unfold size; linarith
    have s0 : 0 ≤ size ν u h z := by unfold size; positivity
    refine (pow_le_pow_left₀ s0 le q).trans ?_
    have key := Real.pow_arith_mean_le_arith_mean_pow univ ![(1/11 : ℝ), 2/11, 2/11, 6/11]
      ![11 * |overlap u h z|, 11 * r z.1, 11 * r z.2, 11 * m]
      (fun i _ => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)
      (fun i _ => by have := r0 z.1; have := r0 z.2; fin_cases i <;> simp <;> positivity) q
    simp only [Fin.sum_univ_four, Matrix.cons_val, mul_pow] at key
    calc _ = (1 / 11 * (11 * |overlap u h z|) + 2 / 11 * (11 * r z.1) + 2 / 11 * (11 * r z.2) +
          6 / 11 * (11 * m)) ^ q := by congr 1; ring
      _ ≤ _ := key
      _ = _ := by ring
  have hz1 : Bounded fun z : S × S => r z.1 ^ q := (hr.pow q).comp measurable_fst
  have hz2 : Bounded fun z : S × S => r z.2 ^ q := (hr.pow q).comp measurable_snd
  have rJ : ∫ s, r s ^ q ∂ν ≤ J := by
    simp only [J]
    rw [integral_prod _ ((hR.abs.pow q).integrable _)]
    refine integral_mono ((hr.pow q).integrable _) ?_ fun s =>
      pow_integral_le (section_ s).abs (fun _ => abs_nonneg _) ν q
    have := (hR.abs.pow q).kernel (ProbabilityTheory.Kernel.const S ν)
    simpa only [ProbabilityTheory.Kernel.const_apply] using this.integrable ν
  have mJ : m ^ q ≤ J := pow_integral_le hR.abs (fun _ => abs_nonneg _) _ q
  have b1 := (hR.abs.pow q).const_mul (1/11)
  have b2 := hz1.const_mul (2/11)
  have b3 := hz2.const_mul (2/11)
  refine (integral_mono (((size_bounded ν hu hh).pow q).integrable _)
    (((((b1.add b2).add b3).add (.const _)).const_mul _).integrable _) point).trans ?_
  rw [integral_const_mul, integral_add (((b1.add b2).add b3).integrable _) (integrable_const _),
    integral_add ((b1.add b2).integrable _) (b3.integrable _),
    integral_add (b1.integrable _) (b2.integrable _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_pair_fst (fun s => r s ^ q), integral_pair_snd (fun s => r s ^ q)]
  simp only [integral_const, probReal_univ, one_smul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change 1 / 11 * J + _ + _ + _ ≤ J
  linarith

/-- The mean truncation error in one degree, with a free weight. -/
theorem integral_pair_size_le (hu : ∀ a, Bounded fun s => u s a)
    (hF : ∀ k, Bounded fun s => F s k) (hh : Bounded h) (b : ℕ) {l : ℝ} (hl : 0 < l) :
    ∫ z, |pair F z| * size ν u h z ^ b ∂ν.prod ν ≤
      (l * ∫ s, (∑ k, F s k ^ 2) ^ 2 ∂ν +
        l⁻¹ * (11 ^ (2 * b) * ∫ z, overlap u h z ^ (2 * b) ∂ν.prod ν)) / 2 := by
  let n : S → ℝ := fun s => ∑ k, F s k ^ 2
  have hn : Bounded n := Bounded.sum _ fun k => (hF k).pow 2
  have point (z : S × S) : |pair F z| * size ν u h z ^ b ≤
      (l * ((n z.1 ^ 2 + n z.2 ^ 2) / 2) + l⁻¹ * size ν u h z ^ (2 * b)) / 2 := by
    have p2 : |pair F z| ^ 2 ≤ (n z.1 ^ 2 + n z.2 ^ 2) / 2 := by
      have := sum_mul_sq_le_sq_mul_sq univ (F z.1) (F z.2)
      rw [sq_abs]
      refine this.trans ?_
      change n z.1 * n z.2 ≤ _
      nlinarith [sq_nonneg (n z.1 - n z.2)]
    rw [mul_comm 2 b, pow_mul]
    have q := two_mul_le_add_sq (l * |pair F z|) (size ν u h z ^ b)
    have : |pair F z| * size ν u h z ^ b ≤
        (l * |pair F z| ^ 2 + l⁻¹ * (size ν u h z ^ b) ^ 2) / 2 := by
      have e : l⁻¹ * (2 * (l * |pair F z|) * size ν u h z ^ b) =
        2 * (|pair F z| * size ν u h z ^ b) := by field_simp
      have := mul_le_mul_of_nonneg_left q (inv_pos.2 hl).le
      rw [e] at this
      have e2 : l⁻¹ * ((l * |pair F z|) ^ 2 + (size ν u h z ^ b) ^ 2) =
        l * |pair F z| ^ 2 + l⁻¹ * (size ν u h z ^ b) ^ 2 := by field_simp
      rw [e2] at this
      linarith
    refine this.trans ?_
    gcongr
  have b1 := ((hn.pow 2).comp (measurable_fst (β := S)))
  have b2 := ((hn.pow 2).comp (measurable_snd (α := S)))
  have b3 := (((b1.add b2).div_const 2).const_mul l)
  have b4 := ((size_bounded ν hu hh).pow (2 * b)).const_mul l⁻¹
  refine (integral_mono (((pair_bounded hF).abs.mul ((size_bounded ν hu hh).pow b)).integrable _)
    (((b3.add b4).div_const 2).integrable _) point).trans ?_
  rw [integral_div, integral_add (b3.integrable _) (b4.integrable _), integral_const_mul,
    integral_const_mul, integral_div, integral_add (b1.integrable _) (b2.integrable _),
    integral_pair_fst (fun s => n s ^ 2), integral_pair_snd (fun s => n s ^ 2), add_self_div_two]
  have key := integral_size_pow_le ν hu hh (2 * b)
  simp_rw [(even_two_mul b).pow_abs] at key
  have : l⁻¹ * ∫ z, size ν u h z ^ (2 * b) ∂ν.prod ν ≤
    l⁻¹ * (11 ^ (2 * b) * ∫ z, overlap u h z ^ (2 * b) ∂ν.prod ν) :=
    mul_le_mul_of_nonneg_left key (inv_pos.2 hl).le
  change (l * ∫ s, n s ^ 2 ∂ν + _) / 2 ≤ (l * ∫ s, n s ^ 2 ∂ν + _) / 2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
