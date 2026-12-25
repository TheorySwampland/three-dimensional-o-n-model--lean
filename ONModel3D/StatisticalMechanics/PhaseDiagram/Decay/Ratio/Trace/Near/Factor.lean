module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Mixing

/-! The table of two groups of windows with small mutual two-point functions is nearly the
product of the two tables. One pair of windows is removed from each group by
large-charge/labelexchange.md (1), and the exponent is halved in every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MeasureTheory
open Duration (Window windowed two windowed_nonneg)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K ε E : ℝ} {P P' M M' : Multiset Window} {l : ℕ}

theorem root_gap {u v w B e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : 0 ≤ B) (he : 0 ≤ e)
    (h1 : u ≤ B ^ 2) (h2 : v ≤ B ^ 2) (h3 : w ≤ e ^ 2) (h4 : √u ≤ √v + √w) (h5 : √v ≤ √u + √w) :
    |u - v| ≤ 2 * B * e := by
  have a1 : √u ≤ B := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hB)
  have a2 : √v ≤ B := (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hB)
  have a3 : √w ≤ e := (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq he)
  have a4 : u - v = (√u - √v) * (√u + √v) := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  have a5 : |√u - √v| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  have a6 : 0 ≤ √u + √v := by positivity
  rw [a4, abs_mul, abs_of_nonneg a6]
  exact (mul_le_mul a5 (by linarith : √u + √v ≤ 2 * B) a6 he).trans_eq (by ring)

/-- The bound of all tables with at most `l` positive windows. -/
def cap (K : ℝ) (l : ℕ) : ℝ := ((l:ℝ) ^ 2 * K) ^ l

theorem base_one (hK : 1 ≤ K) (hl : 1 ≤ l) : 1 ≤ (l:ℝ) ^ 2 * K := by
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl1) hK

theorem cap_one (hK : 1 ≤ K) (hl : 1 ≤ l) : 1 ≤ cap K l := one_le_pow₀ (base_one hK hl)

theorem Split.le_cap (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (s : Split i j ν K ε P P' M M') (hc : (P + P').card ≤ l) :
    windowed i j ν (P + P') (M + M') ≤ cap K l :=
  (table_le h hij hK hl s.positive s.negative hc s.pair).trans (pow_le_pow_right₀ (base_one hK hl) hc)

theorem Split.off_cap (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (h0 : 0 ≤ ε) (s : Split i j ν K ε P P' M M') (hc : (P + P').card ≤ l)
    (hP : P.card ≠ M.card) : windowed i j ν (P + P') (M + M') ≤ cap K l * ε :=
  (s.off h hij hK h0 hl _ rfl hc hP).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_one hK hl) hc) h0)

theorem Split.nonneg (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (s : Split i j ν K ε P P' M M') : 0 ≤ windowed i j ν (P + P') (M + M') :=
  windowed_nonneg h hij s.positive s.negative

theorem Split.first (s : Split i j ν K ε P P' M M') : Split i j ν K ε P 0 M 0 :=
  s.mono le_rfl (Multiset.zero_le _) le_rfl (Multiset.zero_le _)

theorem Split.last (s : Split i j ν K ε P P' M M') : Split i j ν K ε 0 P' 0 M' :=
  s.mono (Multiset.zero_le _) le_rfl (Multiset.zero_le _) le_rfl

/-- The two tables of one group. -/
theorem Split.single (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (s : Split i j ν K ε P P' M M') (hc : (P + P').card ≤ l) :
    (0 ≤ windowed i j ν P M ∧ windowed i j ν P M ≤ cap K l) ∧
      0 ≤ windowed i j ν P' M' ∧ windowed i j ν P' M' ≤ cap K l := by
  rw [Multiset.card_add] at hc
  have h1 := s.first.nonneg h hij
  have h2 := s.first.le_cap (l := l) h hij hK hl (by rw [add_zero]; omega)
  have h3 := s.last.nonneg h hij
  have h4 := s.last.le_cap (l := l) h hij hK hl (by rw [zero_add]; omega)
  simp only [add_zero, zero_add] at h1 h2 h3 h4
  exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The comparison after the removal of one pair from each group. -/
theorem Split.remove (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (h0 : 0 ≤ ε) (hE : ε ≤ E) {a b c d : Window}
    (s : Split i j ν K ε (a ::ₘ P) (b ::ₘ P') (c ::ₘ M) (d ::ₘ M'))
    (hP : P.card = M.card) (hc : P.card + P'.card + 2 ≤ l)
    (e1 : |windowed i j ν (P + P') (M + M') - windowed i j ν P M * windowed i j ν P' M'| ≤ E)
    (e2 : |windowed i j ν (a ::ₘ P + P') (c ::ₘ M + M') -
      windowed i j ν (a ::ₘ P) (c ::ₘ M) * windowed i j ν P' M'| ≤ E)
    (e3 : |windowed i j ν (P + b ::ₘ P') (M + d ::ₘ M') -
      windowed i j ν P M * windowed i j ν (b ::ₘ P') (d ::ₘ M')| ≤ E) :
    windowed i j ν P M * windowed i j ν P' M' *
      |windowed i j ν (a ::ₘ P + b ::ₘ P') (c ::ₘ M + d ::ₘ M') -
        windowed i j ν (a ::ₘ P) (c ::ₘ M) * windowed i j ν (b ::ₘ P') (d ::ₘ M')| ≤
      5 * cap K l ^ 2 * E := by
  set B := cap K l with hBd
  have hB : 1 ≤ B := cap_one hK hl
  have hE0 : 0 ≤ E := h0.trans hE
  have lP := Multiset.le_cons_self P a
  have lP' := Multiset.le_cons_self P' b
  have lM := Multiset.le_cons_self M c
  have lM' := Multiset.le_cons_self M' d
  have s0 := s.mono lP lP' lM lM'
  have s1 := s.mono le_rfl lP' le_rfl lM'
  have s2 := s.mono lP le_rfl lM le_rfl
  have s3 := s.mono le_rfl lP' lM le_rfl
  have s4 := s.mono lP le_rfl le_rfl lM'
  have c0 : (P + P').card ≤ l := by rw [Multiset.card_add]; omega
  have c1 : (a ::ₘ P + P').card ≤ l := by rw [Multiset.card_add, Multiset.card_cons]; omega
  have c2 : (P + b ::ₘ P').card ≤ l := by rw [Multiset.card_add, Multiset.card_cons]; omega
  have c3 : (a ::ₘ P + b ::ₘ P').card ≤ l := by
    rw [Multiset.card_add, Multiset.card_cons, Multiset.card_cons]; omega
  have g0 := s0.le_cap h hij hK hl c0
  have g1 := s1.le_cap h hij hK hl c1
  have g2 := s2.le_cap h hij hK hl c2
  have g3 := s.le_cap h hij hK hl c3
  have g4 := s3.off_cap h hij hK hl h0 c1 (by rw [Multiset.card_cons]; omega)
  have g5 := s4.off_cap h hij hK hl h0 c2 (by rw [Multiset.card_cons]; omega)
  have n0 := s0.nonneg h hij
  have n1 := s1.nonneg h hij
  have n2 := s2.nonneg h hij
  have n3 := s.nonneg h hij
  have n4 := s3.nonneg h hij
  have n5 := s4.nonneg h hij
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := s0.single h hij hK hl c0
  obtain ⟨⟨m5, m6⟩, m7, m8⟩ := s.single h hij hK hl c3
  have key := cross h hij (P := P + P') (M := M + M') (s.positive a (by simp)) (s.positive b (by simp))
    (s.negative c (by simp)) (s.negative d (by simp)) s0.positive s0.negative
  have r1 : a ::ₘ b ::ₘ (P + P') = a ::ₘ P + b ::ₘ P' := by
    rw [Multiset.cons_add, Multiset.add_cons]
  have r2 : c ::ₘ d ::ₘ (M + M') = c ::ₘ M + d ::ₘ M' := by
    rw [Multiset.cons_add, Multiset.add_cons]
  rw [r1, r2, ← Multiset.cons_add, ← Multiset.cons_add, ← Multiset.add_cons, ← Multiset.add_cons] at key
  rw [← hBd] at g0 g1 g2 g3 g4 g5 m2 m4 m6 m8
  have gap := root_gap (B := B) (e := B * ε) (mul_nonneg n3 n0) (mul_nonneg n1 n2) (by linarith)
    (by positivity) (by rw [sq]; exact mul_le_mul g3 g0 n0 (by linarith))
    (by rw [sq]; exact mul_le_mul g1 g2 n2 (by linarith))
    (by rw [sq]; exact mul_le_mul g4 g5 n5 (by positivity)) key.1 key.2
  set T := windowed i j ν (a ::ₘ P + b ::ₘ P') (c ::ₘ M + d ::ₘ M')
  set T0 := windowed i j ν (P + P') (M + M')
  set T1 := windowed i j ν (a ::ₘ P + P') (c ::ₘ M + M')
  set T2 := windowed i j ν (P + b ::ₘ P') (M + d ::ₘ M')
  set x := windowed i j ν P M
  set y := windowed i j ν P' M'
  set X := windowed i j ν (a ::ₘ P) (c ::ₘ M)
  set Y := windowed i j ν (b ::ₘ P') (d ::ₘ M')
  have hBB : B ≤ B ^ 2 := by nlinarith
  have t1 : |(x * y - T0) * T| ≤ E * B := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg n3]
    exact mul_le_mul e1 g3 n3 hE0
  have t2 : |(T1 - X * y) * T2| ≤ E * B := by
    rw [abs_mul, abs_of_nonneg n2]
    exact mul_le_mul e2 g2 n2 hE0
  have t3 : |X * y * (T2 - x * Y)| ≤ B ^ 2 * E := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg m5 m3), sq]
    exact mul_le_mul (mul_le_mul m6 m4 m3 (by linarith)) e3 (abs_nonneg _) (by positivity)
  have t4 : 2 * B * (B * ε) ≤ 2 * B ^ 2 * E := by
    have : 2 * B * (B * ε) = 2 * B ^ 2 * ε := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have t5 : E * B ≤ B ^ 2 * E := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hBB hE0
  have hs : x * y * (T - X * Y) = (x * y - T0) * T + (T * T0 - T1 * T2) + (T1 - X * y) * T2 +
      X * y * (T2 - x * Y) := by ring
  rw [← abs_of_nonneg (mul_nonneg m1 m3), ← abs_mul, hs]
  refine (abs_add_le _ _).trans ?_
  have u1 := abs_add_le ((x * y - T0) * T + (T * T0 - T1 * T2)) ((T1 - X * y) * T2)
  have u2 := abs_add_le ((x * y - T0) * T) (T * T0 - T1 * T2)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
