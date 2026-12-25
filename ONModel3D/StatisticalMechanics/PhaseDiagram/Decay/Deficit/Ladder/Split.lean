module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Twin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Table

/-! One report with a slope which is split into a small part and a rest: the small part
is expanded to the second order, the step of the rest is kept exactly. In the remainder every term has
the small part as a factor. See positive/change.md (3) and research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [Fintype J] [DecidableEq J] (p : Finset J → Prop) [DecidablePred p] {M : ℝ}

/-- The factor by which the correction changes. -/
def factor (θ : ℝ) (b : Series J ℝ) : Series J ℝ := expo (-cut p (loga (const θ * b)))

/-- The exponent without the irrelevant value at the empty set. -/
def exponent (θ : ℝ) (b : Series J ℝ) : Series J ℝ := -cut p (loga (const θ * b) - 1)

omit [Fintype J] in
theorem factor_eq (θ : ℝ) (b : Series J ℝ) : factor p θ b = expo (exponent p θ b) := by
  ext B
  refine expo_congr fun A _ hA => ?_
  simp only [exponent, Series.neg_apply, cut, Series.sub_apply, Series.one_apply,
    hA.ne_empty, ite_false, sub_zero]

omit [Fintype J] in
theorem exponent_start (θ : ℝ) (b : Series J ℝ) : exponent p θ b ∅ = 0 := by
  have h : (loga (const θ * b) - 1 : Series J ℝ) ∅ = 0 := by
    rw [Series.sub_apply, loga, Fintype.sum_unique, parts_empty, Series.one_apply]
    have h1 : ∏ A ∈ (∅ : Finset (Finset J)), (const θ * b : Series J ℝ) A = 1 := prod_empty
    simp [h1]
  rw [exponent, Series.neg_apply, cut, h, ite_self, _root_.neg_zero]

/-- The second order of the factor. -/
def second (b : Series J ℝ) : Series J ℝ :=
  const (1/2) * (cut p (cut p b * cut p b) + cut p b * cut p b)

theorem smooth_theta : Smooth (J := J) M 0 fun θ _ => const θ :=
  smooth_const two_pos.le fun _ h => h

theorem smooth_number (c : ℝ) : Smooth (J := J) M 0 fun _ _ => const c :=
  smooth_const (abs_nonneg c) fun _ _ => le_rfl

theorem smooth_low : Smooth M 1 fun _ b => cut p b := smooth_slope.cut p

theorem smooth_square : Smooth M 2 fun _ b => cut p b * cut p b :=
  (smooth_low p).times (smooth_low p) rfl fun _ _ => rfl

theorem smooth_second : Smooth M 2 fun _ b => second p b :=
  (smooth_number (1/2)).times (((smooth_square p).cut p).add (smooth_square p)) rfl fun _ _ => rfl

theorem smooth_shift : Smooth (J := J) M 1 fun θ b => const θ * b :=
  smooth_theta.times smooth_slope rfl fun _ _ => rfl

theorem smooth_low_shift : Smooth (J := J) M 1 fun θ b => const θ * cut p b :=
  smooth_theta.times (smooth_low p) rfl fun _ _ => rfl

theorem smooth_theta_two : Smooth (J := J) M 0 fun θ _ => const θ * const θ :=
  smooth_theta.times smooth_theta rfl fun _ _ => rfl

theorem smooth_low_second : Smooth (J := J) M 2 fun θ b =>
    const (1/2) * (const θ * const θ * cut p (cut p b * cut p b)) :=
  (smooth_number (1/2)).times (smooth_theta_two.times ((smooth_square p).cut p) rfl fun _ _ => rfl)
    rfl fun _ _ => rfl

theorem smooth_exponent (hM : 1 ≤ M) (hp : Hereditary p) : Smooth M 3 fun θ b => exponent p θ b -
    (-(const θ * cut p b) + const (1/2) * (const θ * const θ * cut p (cut p b * cut p b))) := by
  have h := ((smooth_parted hM (fun k => (-1) ^ (k-1) * ((k-1).factorial : ℝ))
    (fun θ b hb => by rw [const_mul_apply, hb, mul_zero]) smooth_shift).cut p).neg
  refine h.congr fun θ b => ?_
  have h1 : loga (const θ * b) =
      parted (fun k => (-1) ^ (k-1) * ((k-1).factorial : ℝ)) (const θ * b) := rfl
  have h2 : cut p (const θ * b * (const θ * b)) = const θ * const θ * cut p (cut p b * cut p b) := by
    have h3 : const θ * b * (const θ * b) = const (θ * θ) * (b * b) := by rw [map_mul]; ring
    rw [h3, cut_const_mul, cut_square hp, map_mul]
  have h4 : cut p (const θ * b) = const θ * cut p b := cut_const_mul p _ _
  have h5 : (const ((-1:ℝ) ^ (2-1) * ((2-1).factorial : ℝ) / 2) : Series J ℝ) = -const (1/2) := by
    rw [← map_neg]; norm_num
  have h6 : (const ((-1:ℝ) ^ (0-1) * ((0-1).factorial : ℝ)) : Series J ℝ) = 1 := by
    rw [← map_one const]; norm_num
  simp only [h5, h6]
  rw [← h1, exponent]
  have h8 : loga (const θ * b) - (1 + 1 * (const θ * b) +
      -const (1/2) * (const θ * b * (const θ * b))) = (loga (const θ * b) - 1) +
        (-(const θ * b) + const (1/2) * (const θ * b * (const θ * b))) := by ring
  rw [h8, cut_add, cut_add, cut_neg, h4, cut_const_mul, h2]
  ring

theorem smooth_factor (hM : 1 ≤ M) (hp : Hereditary p) : Smooth M 3 fun θ b => factor p θ b -
    (1 - const θ * cut p b + const θ * const θ * second p b) := by
  have h2 := smooth_exponent p hM hp
  have h4 := smooth_low_shift (M := M) p
  have h5 := smooth_low_second (M := M) p
  have h6 : Smooth (J := J) M 2 fun θ b => exponent p θ b + const θ * cut p b := by
    refine ((h2.mono hM (by norm_num : 2 ≤ 3)).add h5).congr fun θ b => ?_
    ring
  have h3 : Smooth (J := J) M 1 fun θ b => exponent p θ b := by
    refine ((h6.mono hM (by norm_num : 1 ≤ 2)).sub h4).congr fun θ b => ?_
    ring
  have h1 := smooth_parted hM (fun _ => 1) (fun θ b _ => exponent_start p θ b) h3
  have h7 : Smooth (J := J) M 3 fun θ b => const (1/2) *
      ((exponent p θ b + const θ * cut p b) * (exponent p θ b - const θ * cut p b)) :=
    (smooth_number (1/2)).times (h6.times (h3.sub h4) rfl fun _ _ => rfl) rfl fun _ _ => rfl
  refine ((h1.add h2).add h7).congr fun θ b => ?_
  rw [factor_eq, expo_eq_parted, map_one, second]
  ring

/-- The noise coefficient of a table `Γ` with the additive part `h` and the slope `b`. -/
def noiseOf (b Γ h : Series J ℝ) : Series J ℝ := h - cut p b * Γ

/-- The drift coefficient. -/
def driftOf (b Γ h : Series J ℝ) : Series J ℝ := cut p b * noiseOf p b Γ h +
  const (1/2) * ((cut p b * cut p b - cut p (cut p b * cut p b)) * Γ)

/-- One report with the slopes `b`, `h` against the same report with `b'`, `h'`: the difference is
the difference of the noises and of the drifts, up to terms with the change `δ` as a factor. -/
theorem split_step (hM : 1 ≤ M) (hp : Hereditary p) : ∃ C, 0 < C ∧
    ∀ {b b' Γ h h' : Series J ℝ} {θ e δ κ s : ℝ}, b ∅ = 0 → b' ∅ = 0 → ell b ≤ e → ell b' ≤ e →
      ell (b - b') ≤ δ → |θ| ≤ 2 → |θ^2-1| ≤ κ → e ≤ M → ell Γ ≤ s → ell h ≤ e * s →
        ell h' ≤ e * s → ell (h - h') ≤ δ * s →
          ell (factor p θ b * (Γ + const θ * h) - factor p θ b' * (Γ + const θ * h') -
            (const θ * (noiseOf p b Γ h - noiseOf p b' Γ h') -
              (driftOf p b Γ h - driftOf p b' Γ h'))) ≤ C * (δ * (e + κ) * e * s) := by
  obtain ⟨C₁,hC₁,h1⟩ := smooth_factor p hM hp
  obtain ⟨C₂,hC₂,h2⟩ := smooth_second (M := M) p
  have hM0 : 0 ≤ M := by linarith
  refine ⟨C₁*(1+4*M) + 16*C₂ + 2, by positivity, fun {b b' Γ h h' θ e δ κ s} hb0 hb0' hb hb' hd hθ hκ
    heM hs hh hh' hdh => ?_⟩
  have he : 0 ≤ e := (ell_nonneg b).trans hb
  have hδ : 0 ≤ δ := (ell_nonneg _).trans hd
  have hs0 : 0 ≤ s := (ell_nonneg Γ).trans hs
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hκ
  rcases he.eq_or_lt with h0 | h0
  · rw [← h0] at hb hb' hh hh'
    rw [zero_mul] at hh hh'
    rw [eq_zero_of_ell (hb.antisymm (ell_nonneg b)), eq_zero_of_ell (hb'.antisymm (ell_nonneg b')),
      eq_zero_of_ell (hh.antisymm (ell_nonneg h)), eq_zero_of_ell (hh'.antisymm (ell_nonneg h'))]
    simp only [sub_self, mul_zero, ell_zero]
    positivity
  let d : Twin J M := ⟨b, b', θ, e, δ, hb0, hb0', hb, hb', hd, hθ, heM⟩
  obtain ⟨-,f1,f2⟩ := h1 d
  obtain ⟨-,w1,w2⟩ := h2 d
  set F := factor p θ b - (1 - const θ * cut p b + const θ * const θ * second p b) with hF
  set F' := factor p θ b' - (1 - const θ * cut p b' + const θ * const θ * second p b') with hF'
  have f2' : ell (F - F') ≤ C₁ * (δ * e^2) := by
    refine le_of_mul_le_mul_left (f2.trans_eq ?_) h0
    change C₁ * (δ * e^3) = e * (C₁ * (δ * e^2))
    ring
  have w2' : ell (second p b - second p b') ≤ C₂ * (δ * e) := by
    refine le_of_mul_le_mul_left (w2.trans_eq ?_) h0
    change C₂ * (δ * e^2) = e * (C₂ * (δ * e))
    ring
  have hr : ell (cut p b - cut p b') ≤ δ := by
    have h4 : cut p b - cut p b' = cut p (b - b') := by
      rw [sub_eq_add_neg, sub_eq_add_neg, cut_add, cut_neg]
    rw [h4]; exact (ell_cut_le p _).trans hd
  have hr' := (ell_cut_le p b').trans hb'
  have hθ3 : |θ^3| ≤ 8 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg θ) hθ 3).trans (by norm_num)
  have h3 : factor p θ b * (Γ + const θ * h) - factor p θ b' * (Γ + const θ * h') -
      (const θ * (noiseOf p b Γ h - noiseOf p b' Γ h') - (driftOf p b Γ h - driftOf p b' Γ h')) =
        (F - F') * Γ + const θ * ((F - F') * h) + const θ * (F' * (h - h')) +
          const (θ^2-1) * ((second p b - second p b') * Γ) +
          -(const (θ^2-1) * ((cut p b - cut p b') * h)) + -(const (θ^2-1) * (cut p b' * (h - h'))) +
          const (θ^3) * ((second p b - second p b') * h) + const (θ^3) * (second p b' * (h - h')) := by
    simp only [hF, hF', noiseOf, driftOf, second, map_sub, map_pow, map_one]
    linear_combination (Γ * cut p b ^ 2 - Γ * cut p b' ^ 2) * const_half (J := J)
  have hmul {A B : Series J ℝ} {a b : ℝ} (hA : ell A ≤ a) (hB : ell B ≤ b) :
      ell (A * B) ≤ a * b := (ell_mul_le A B).trans
    (mul_le_mul hA hB (ell_nonneg B) ((ell_nonneg A).trans hA))
  have hcon {c a : ℝ} {A : Series J ℝ} {b : ℝ} (hc : |c| ≤ a) (hA : ell A ≤ b) :
      ell (const c * A) ≤ a * b := by
    rw [ell_const_mul]
    exact mul_le_mul hc hA (ell_nonneg A) ((abs_nonneg c).trans hc)
  have hadd {A B : Series J ℝ} {a b : ℝ} (hA : ell A ≤ a) (hB : ell B ≤ b) :
      ell (A + B) ≤ a + b := (ell_add_le A B).trans (add_le_add hA hB)
  have hneg {A : Series J ℝ} {a : ℝ} (hA : ell A ≤ a) : ell (-A) ≤ a := by rwa [ell_neg]
  rw [h3]
  refine (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hmul f2' hs) (hcon hθ (hmul f2' hh)))
    (hcon hθ (hmul f1 hdh))) (hcon hκ (hmul w2' hs))) (hneg (hcon hκ (hmul hr hh))))
    (hneg (hcon hκ (hmul hr' hdh)))) (hcon hθ3 (hmul w2' hh))) (hcon hθ3 (hmul w1 hdh))).trans ?_
  have q0 : 0 ≤ δ * e * s := by positivity
  have q1 : C₁ * (δ * e * s) * (e * e) ≤ C₁ * (δ * e * s) * (M * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heM he) (by positivity)
  have q2 : 0 ≤ C₁ * (1+4*M) * (δ * e * s) * κ := by positivity
  have q3 : 0 ≤ C₂ * (δ * e * s) * κ := by positivity
  have q4 : 0 ≤ δ * e * s * e := by positivity
  change C₁ * (δ * e^2) * s + 2 * (C₁ * (δ * e^2) * (e * s)) + 2 * (C₁ * e^3 * (δ * s)) +
    κ * (C₂ * (δ * e) * s) + κ * (δ * (e * s)) + κ * (e * (δ * s)) +
      8 * (C₂ * (δ * e) * (e * s)) + 8 * (C₂ * e^2 * (δ * s)) ≤ _
  linear_combination 4 * q1 + q2 + 15 * q3 + 2 * q4

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
