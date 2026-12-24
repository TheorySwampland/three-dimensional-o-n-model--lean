module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Steady

/-! The slopes of the conditional means given two σ-algebras,
continuity/scalar-variance/slice.md (3). If the two conditional means of an
observable are close in the mean square and one of them has a nearly constant
slope, then the other slope is close to the same constant in the mean. The first
conditional mean is carried by a half energy, the second by the total energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open MeasureTheory ProbabilityTheory
open Orbit

variable {Ω : Type*} {m m' : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E X Y W U J J₂ J₃ D D₁ D₂ : Ω → ℝ} {C K r : ℝ}
  {M : ℝ → ℝ}

variable (m m' ν) in
/-- The common bound of all terms of second order. -/
def excess (C K : ℝ) (X J D : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (2 * C) * Real.exp (2 * |J ω|) + 4 * envelope m' ν C J 1 ω ^ 4 +
    2 * envelope m ν C X 1 ω ^ 4 + remainder m ν C K X D ω ^ 2 + remainder m' ν C K J D ω ^ 2 + 1

/-- The mean of the common bound. -/
def excessMoment (C K : ℝ) (M : ℝ → ℝ) : ℝ :=
  Real.exp (2 * C) * M 2 + 6 * envelopeMoment C M 1 + 2 * remainderSquare C K M + 1

theorem product_le {q w : ℝ} (a : ℝ) (hw : 0 < w) {t : ℝ} (ht : 0 < t) :
    q * a ≤ t ^ 2 * (q ^ 4 + (w⁻¹) ^ 2) + (t ^ 2)⁻¹ * (a ^ 2 * w) := by
  have h1 : q * a = (t * (q * Real.sqrt w⁻¹)) * (t⁻¹ * (a * Real.sqrt w)) := by
    have : Real.sqrt w⁻¹ * Real.sqrt w = 1 := by
      rw [← Real.sqrt_mul (by positivity), inv_mul_cancel₀ hw.ne', Real.sqrt_one]
    calc q * a = q * a * (Real.sqrt w⁻¹ * Real.sqrt w) * (t * t⁻¹) := by
          rw [this, mul_inv_cancel₀ ht.ne']; ring
      _ = _ := by ring
  have h2 : (t * (q * Real.sqrt w⁻¹)) ^ 2 = t ^ 2 * (q ^ 2 * w⁻¹) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have h3 : (t⁻¹ * (a * Real.sqrt w)) ^ 2 = (t ^ 2)⁻¹ * (a ^ 2 * w) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hw.le, inv_pow]
  have h4 : q ^ 2 * w⁻¹ ≤ q ^ 4 + (w⁻¹) ^ 2 := by nlinarith [sq_nonneg (q ^ 2 - w⁻¹)]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
  rw [← h2] at h5
  rw [h1, ← h3]
  nlinarith [sq_nonneg (t * (q * Real.sqrt w⁻¹) - t⁻¹ * (a * Real.sqrt w)),
    sq_nonneg (t⁻¹ * (a * Real.sqrt w)), sq_nonneg (t * (q * Real.sqrt w⁻¹))]

/-- The elementary inequality behind the comparison. -/
theorem absorb {q θ θ' ρ ρ' w a b s s' t B : ℝ} (hq : 0 ≤ q) (hθ : q ≤ θ') (h1 : 1 ≤ θ')
    (hw : 0 < w) (hB : (w⁻¹) ^ 2 ≤ B) (ht : 0 < t)
    (h : t * s' ≤ q * a + q * b + q * (θ * (t * s + |ρ| * t ^ 2)) + |ρ'| * t ^ 2) :
    t * s' ≤ t ^ 2 * (2 * (B + 4 * θ' ^ 4 + 2 * θ ^ 4 + ρ ^ 2 + ρ' ^ 2 + 1)) +
      (t ^ 2)⁻¹ * (a ^ 2 * w + b ^ 2) + s ^ 2 := by
  have b1 := product_le (q := q) a hw ht
  have b2 := product_le (q := q) b one_pos ht
  rw [mul_one, inv_one, one_pow] at b2
  have hq4 : q ^ 4 ≤ θ' ^ 4 := pow_le_pow_left₀ hq hθ 4
  have t0 := sq_nonneg t
  have hθ4 : 1 ≤ θ' ^ 4 := one_le_pow₀ h1
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hB
  have hp : 0 ≤ θ ^ 4 := (Even.pow_nonneg (by decide) θ)
  have a1 : (q * θ) ^ 2 ≤ θ' ^ 4 + θ ^ 4 := by nlinarith [sq_nonneg (q ^ 2 - θ ^ 2)]
  have b3 : q * (θ * (t * s)) ≤ t ^ 2 * (θ' ^ 4 + θ ^ 4) + s ^ 2 := by
    have a2 := mul_le_mul_of_nonneg_left a1 t0
    nlinarith [sq_nonneg (t * (q * θ) - s), sq_nonneg (t * (q * θ)), sq_nonneg s]
  have b4 : q * (θ * |ρ|) ≤ θ' ^ 4 + θ ^ 4 + ρ ^ 2 := by
    rw [← sq_abs ρ]
    nlinarith [sq_nonneg (q * θ - |ρ|), sq_nonneg (q * θ), sq_nonneg |ρ|]
  have b5 : |ρ'| ≤ ρ' ^ 2 + 1 := by
    rw [← sq_abs ρ']
    nlinarith [sq_nonneg (|ρ'| - 1), abs_nonneg ρ']
  have c1 : t ^ 2 * (q ^ 4 + (w⁻¹) ^ 2) + t ^ 2 * (q ^ 4 + 1) + t ^ 2 * (θ' ^ 4 + θ ^ 4) +
      t ^ 2 * (q * (θ * |ρ|)) + t ^ 2 * |ρ'| ≤
        t ^ 2 * (2 * (B + 4 * θ' ^ 4 + 2 * θ ^ 4 + ρ ^ 2 + ρ' ^ 2 + 1)) := by
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ t0
    linarith [sq_nonneg ρ, sq_nonneg ρ']
  have e : q * (θ * (t * s + |ρ| * t ^ 2)) = q * (θ * (t * s)) + t ^ 2 * (q * (θ * |ρ|)) := by ring
  rw [e] at h
  rw [mul_add (t ^ 2)⁻¹]
  linarith

/-- The pointwise comparison at one time. -/
theorem point_compare (h : IsRegular T E X Y W C) (h' : IsRegular T U J J₂ J₃ C)
    (hD : IsSmooth T D D₁ D₂ K) (hr : |r| ≤ K) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {ω : Ω}
    (e : ctilt m ν T E D t ω = cond m ν D (T.move t ω) * ctilt m ν T E (fun _ => 1) t ω)
    (e' : ctilt m' ν T U D t ω = cond m' ν D (T.move t ω) * ctilt m' ν T U (fun _ => 1) t ω) :
    t * |condSlope m' ν J D D₁ ω - r| ≤ t ^ 2 * (2 * excess m m' ν C K X J D ω) +
      (t ^ 2)⁻¹ * (|cond m' ν D (T.move t ω) - cond m ν D (T.move t ω)| ^ 2 *
        Real.exp (U (T.move t ω) - U ω) + |cond m' ν D ω - cond m ν D ω| ^ 2) +
      |condSlope m ν X D D₁ ω - r| ^ 2 := by
  have habs : |t| ≤ ((1 : ℕ) : ℝ) := by rwa [abs_of_pos ht, Nat.cast_one]
  have p1 := abs_expansion (m := m) (ν := ν) h hD hr ht.le ht1 ω
  have p2 := slope_expansion (m := m') (ν := ν) h' hD hr ht.le ht1 ω
  have l1 := h.lower (m := m) (ν := ν) habs ω
  have g1 := h'.abs_ctilt_le (m := m') (ν := ν) (F := fun _ => 1)
    (fun σ => (h'.growth σ).1) habs ω
  have q1 := ctilt_one_pos (m := m) (ν := ν) (T := T) h.first.base t ω
  have q2 := ctilt_one_pos (m := m') (ν := ν) (T := T) h'.first.base t ω
  have o1 := h.one_le_envelope (m := m) (ν := ν) 1 ω
  have o2 := h'.one_le_envelope (m := m') (ν := ν) 1 ω
  have w0 := h'.abs_energy t ω
  have hC := (abs_nonneg _).trans (h.bound_second ω)
  rw [e] at p1
  rw [e'] at p2
  rw [abs_of_pos q2] at g1
  have hwi : (Real.exp (U (T.move t ω) - U ω))⁻¹ ^ 2 ≤ Real.exp (2 * C) * Real.exp (2 * |J ω|) := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have a1 : (|J ω| + C * |t|) * |t| ≤ |J ω| + C := by
      rw [abs_of_pos ht]
      have : 0 ≤ |J ω| + C * t := by positivity
      calc (|J ω| + C * t) * t ≤ |J ω| + C * t := mul_le_of_le_one_right this ht1
        _ ≤ |J ω| + C := by gcongr; exact mul_le_of_le_one_right hC ht1
    have a2 := (neg_le_abs _).trans (w0.trans a1)
    push_cast
    linarith
  refine absorb q2.le g1 o2 (Real.exp_pos _) hwi ht ?_
  generalize ctilt m ν T E (fun _ => 1) t ω = q at *
  generalize ctilt m' ν T U (fun _ => 1) t ω = q' at *
  generalize envelope m ν C X 1 ω = θ at *
  generalize remainder m ν C K X D ω = ρ at *
  generalize remainder m' ν C K J D ω = ρ' at *
  generalize cond m ν D (T.move t ω) = P₁ at *
  generalize cond m' ν D (T.move t ω) = P₁' at *
  generalize cond m ν D ω = P at *
  generalize cond m' ν D ω = P' at *
  generalize condSlope m ν X D D₁ ω = S at *
  generalize condSlope m' ν J D D₁ ω = S' at *
  have hinc : |P₁ - P - t * r| ≤ θ * (t * |S - r| + |ρ| * t ^ 2) := by
    have a1 : q * |P₁ - P - t * r| ≤ t * |S - r| + |ρ| * t ^ 2 := by
      have a2 : q * |P₁ - P - t * r| = |P₁ * q - (P + t * r) * q| := by
        rw [← abs_of_pos q1, ← abs_mul, abs_of_pos q1]
        congr 1
        ring
      have a3 : |t * (S - r)| = t * |S - r| := by rw [abs_mul, abs_of_pos ht]
      have a4 := abs_sub_abs_le_abs_sub (P₁ * q - (P + t * r) * q) (t * (S - r))
      have a5 := mul_le_mul_of_nonneg_right (le_abs_self ρ) (sq_nonneg t)
      rw [a2]
      linarith
    calc |P₁ - P - t * r| ≤ (θ * q) * |P₁ - P - t * r| := le_mul_of_one_le_left (abs_nonneg _) l1
      _ = θ * (q * |P₁ - P - t * r|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a1 : |P₁' * q' - (P' + t * r) * q'| = q' * |P₁' - P' - t * r| := by
    rw [← abs_of_pos q2, ← abs_mul, abs_of_pos q2]
    congr 1
    ring
  have a2 : |P₁' - P' - t * r| ≤ |P₁' - P₁| + |P' - P| + |P₁ - P - t * r| := by
    have a3 : P₁' - P' - t * r = (P₁' - P₁) - (P' - P) + (P₁ - P - t * r) := by ring
    rw [a3]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have a4 := mul_le_mul_of_nonneg_left (a2.trans (add_le_add le_rfl hinc)) q2.le
  have a5 := mul_le_mul_of_nonneg_right (le_abs_self ρ') (sq_nonneg t)
  rw [a1] at p2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
