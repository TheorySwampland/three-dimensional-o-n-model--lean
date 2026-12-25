module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Factor

/-! Induction over the number of windows: two groups of neutral windows with mutual two-point
functions at most `K ε` decouple up to a power of `ε`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MeasureTheory
open Duration (Window windowed two windowed_nonneg)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K ε E t : ℝ} {P P' M M' : Multiset Window} {l : ℕ}

/-- The defect of the product. -/
def gap (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P P' M M' : Multiset Window) :
    ℝ := windowed i j ν (P + P') (M + M') - windowed i j ν P M * windowed i j ν P' M'

/-- Both tables are bounded by the products of two smaller tables. -/
theorem Split.upper (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (h0 : 0 ≤ ε) (hE : ε ≤ E) (ht : 0 ≤ t) {c d : Window}
    (s : Split i j ν K ε P P' (c ::ₘ M) (d ::ₘ M'))
    (hP : P.card = M.card + 1) (hP' : P'.card = M'.card + 1) (hc : P.card + P'.card ≤ l)
    (hB : ∀ a Q b Q', P = a ::ₘ Q → P' = b ::ₘ Q' →
      |gap i j ν Q Q' M M'| ≤ E ∧ windowed i j ν Q M * windowed i j ν Q' M' ≤ t) :
    |gap i j ν P P' (c ::ₘ M) (d ::ₘ M')| ≤ ((l:ℝ) ^ 2 * K) ^ 2 * cap K l * (t + E) := by
  have hE0 : 0 ≤ E := h0.trans hE
  set A := (l:ℝ) ^ 2 * K with hA
  have hA1 : 1 ≤ A := base_one hK hl
  have hB1 : 1 ≤ cap K l := cap_one hK hl
  have hcP : (P + P').card ≤ l := by rwa [Multiset.card_add]
  have fin : A ^ 2 * (t + E) ≤ A ^ 2 * cap K l * (t + E) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hB1) (by positivity)
  have fin' : A ^ 2 * (cap K l * ε) ≤ A ^ 2 * cap K l * (t + E) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      (by positivity)
  have hAA : A ≤ A ^ 2 := by nlinarith
  have hc0 : 0 ≤ c := s.negative c (by simp)
  have hd0 : 0 ≤ d := s.negative d (by simp)
  have hM : ∀ v ∈ M, 0 ≤ v := fun v hv => s.negative v (by simp [hv])
  have hM' : ∀ v ∈ M', 0 ≤ v := fun v hv => s.negative v (by simp [hv])
  have hPn : ∀ v ∈ P, 0 ≤ v := fun v hv => s.positive v (by simp [hv])
  have hPn' : ∀ v ∈ P', 0 ≤ v := fun v hv => s.positive v (by simp [hv])
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := s.single h hij hK hl hcP
  -- the product of the two tables
  have first : windowed i j ν P (c ::ₘ M) * windowed i j ν P' (d ::ₘ M') ≤ A ^ 2 * (t + E) := by
    obtain ⟨a, Q, rfl, h1⟩ := pivot h hij hPn hc0 hM hP
    obtain ⟨b, Q', rfl, h2⟩ := pivot h hij hPn' hd0 hM' hP'
    have hQ := windowed_nonneg (P := Q) h hij (fun v hv => hPn v (Multiset.mem_cons_of_mem hv)) hM
    have hQ' := windowed_nonneg (P := Q') h hij (fun v hv => hPn' v (Multiset.mem_cons_of_mem hv)) hM'
    have k1 : windowed i j ν (a ::ₘ Q) (c ::ₘ M) ≤ A * windowed i j ν Q M := by
      refine h1.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (s.pair a (by simp) c (by simp))
        (windowed_nonneg h hij (by simpa using hPn a (by simp)) (by simpa using hc0))
        (by positivity)) hQ
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show _ ≤ l by omega)) 2
    have k2 : windowed i j ν (b ::ₘ Q') (d ::ₘ M') ≤ A * windowed i j ν Q' M' := by
      refine h2.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (s.pair b (by simp) d (by simp))
        (windowed_nonneg h hij (by simpa using hPn' b (by simp)) (by simpa using hd0))
        (by positivity)) hQ'
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show _ ≤ l by omega)) 2
    calc _ ≤ (A * windowed i j ν Q M) * (A * windowed i j ν Q' M') :=
          mul_le_mul k1 k2 m3 (by positivity)
      _ = A ^ 2 * (windowed i j ν Q M * windowed i j ν Q' M') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hB a Q b Q' rfl rfl).2.trans (by linarith)) (by positivity)
  -- the joint table
  have second : windowed i j ν (P + P') (c ::ₘ M + d ::ₘ M') ≤ A ^ 2 * cap K l * (t + E) := by
    have hN : ∀ v ∈ M + d ::ₘ M', 0 ≤ v := fun v hv => s.negative v (by
      rw [Multiset.cons_add]; exact Multiset.mem_cons_of_mem hv)
    have hN' : ∀ v ∈ M + M', 0 ≤ v := fun v hv => hN v (by
      rw [Multiset.add_cons]; exact Multiset.mem_cons_of_mem hv)
    rw [Multiset.cons_add]
    refine (pivot_le h hij s.positive hc0 hN (by simp; omega) hcP
      (B := K * (A * (cap K l * (t + E)))) fun a Q hQ => ?_).trans_eq (by rw [hA]; ring)
    have ha : a ∈ P + P' := hQ ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨P, rfl⟩ := Multiset.exists_cons_of_mem ha
      have hQ' : Q = P + P' := by
        rw [Multiset.cons_add] at hQ
        exact ((Multiset.cons_inj_right a).mp hQ).symm
      subst hQ'
      have s1 := s.mono (Multiset.le_cons_self P a) le_rfl (Multiset.le_cons_self M c) le_rfl
      refine mul_le_mul (s.pair a (by simp) c (by simp)) ?_ (s1.nonneg h hij) (by linarith)
      rw [Multiset.add_cons]
      rw [Multiset.card_cons] at hP hc
      have s2 := s1.mono le_rfl le_rfl le_rfl (Multiset.le_cons_self M' d)
      refine (pivot_le h hij s1.positive hd0 hN' (by simp; omega) (l := l) (by simp; omega)
        (B := K * (cap K l * (t + E))) fun b Q hQ => ?_).trans_eq (by rw [hA]; ring)
      have hb : b ∈ P + P' := hQ ▸ Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp hb with hb | hb
      · obtain ⟨P, rfl⟩ := Multiset.exists_cons_of_mem hb
        have hQ' : Q = P + P' := by
          rw [Multiset.cons_add] at hQ
          exact ((Multiset.cons_inj_right b).mp hQ).symm
        subst hQ'
        have s3 := s2.mono (Multiset.le_cons_self P b) le_rfl le_rfl le_rfl
        have g := s3.le_cap h hij hK hl (by simp at hc ⊢; omega)
        refine (mul_le_mul (s.left b (by simp) d (by simp)) g (s3.nonneg h hij)
          (by positivity)).trans ?_
        have : K * ε * cap K l = K * (cap K l * ε) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          (by linarith)
      · obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem hb
        have hQ' : Q = P + P' := by
          rw [Multiset.add_cons] at hQ
          exact ((Multiset.cons_inj_right b).mp hQ).symm
        subst hQ'
        have s3 := s2.mono le_rfl (Multiset.le_cons_self P' b) le_rfl le_rfl
        obtain ⟨g1, g2⟩ := hB a P b P' rfl rfl
        refine mul_le_mul (s.pair b (by simp) d (by simp)) ?_ (s3.nonneg h hij) (by linarith)
        have g3 := (abs_le.mp g1).2
        rw [gap] at g3
        have g4 : t + E ≤ cap K l * (t + E) := le_mul_of_one_le_left (by linarith) hB1
        linarith
    · obtain ⟨P', rfl⟩ := Multiset.exists_cons_of_mem ha
      have hQ' : Q = P + P' := by
        rw [Multiset.add_cons] at hQ
        exact ((Multiset.cons_inj_right a).mp hQ).symm
      subst hQ'
      have s1 := s.mono le_rfl (Multiset.le_cons_self P' a) (Multiset.le_cons_self M c) le_rfl
      have g := s1.le_cap h hij hK hl (by simp at hc ⊢; omega)
      refine (mul_le_mul (s.right a (by simp) c (by simp)) g (s1.nonneg h hij)
        (by positivity)).trans ?_
      have : K * ε * cap K l = K * (cap K l * ε) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have g4 : cap K l * ε ≤ cap K l * (t + E) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact g4.trans (le_mul_of_one_le_left (by positivity) hA1)
  have n1 := s.nonneg h hij
  rw [gap]
  exact abs_le.mpr ⟨by linarith [mul_nonneg m1 m3], by linarith [mul_nonneg m1 m3]⟩

theorem gap_zero (P' M' : Multiset Window) : gap i j ν 0 P' 0 M' = 0 := by
  rw [gap, zero_add, zero_add, Duration.windowed_zero, one_mul, sub_self]

theorem gap_empty (P M : Multiset Window) : gap i j ν P 0 M 0 = 0 := by
  rw [gap, add_zero, add_zero, Duration.windowed_zero, mul_one, sub_self]

/-- Two neutral groups decouple. -/
theorem decouple (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hK : 1 ≤ K) (hl : 1 ≤ l) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (P P' M M' : Multiset Window), 0 ≤ ε → ε ≤ 1 →
      Split i j ν K ε P P' M M' → P.card = M.card → P'.card = M'.card → P.card + P'.card ≤ n →
        P.card + P'.card ≤ l → |gap i j ν P P' M M'| ≤ C * ε ^ ((1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun ε P P' M M' _ _ _ h1 _ h3 _ => ?_⟩
    have hP : P = 0 := Multiset.card_eq_zero.mp (by omega)
    have hM : M = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hP, hM, gap_zero, abs_zero, zero_mul]
  | succ n ih =>
    obtain ⟨C, hC, ih⟩ := ih
    set A := ((l:ℝ) ^ 2 * K) ^ 2 * cap K l with hA
    set B := cap K l with hBd
    have hB : 1 ≤ B := cap_one hK hl
    have hA1 : 0 ≤ A := by positivity
    refine ⟨√(6 * A * B ^ 2 * (C + 1)), by positivity, ?_⟩
    intro ε P P' M M' h0 h1 s hP hP' hn hc
    set e := ε ^ ((1 / 2 : ℝ) ^ n) with he
    have hh : (0:ℝ) < (1 / 2) ^ n := by positivity
    have hh1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have he0 : 0 ≤ e := Real.rpow_nonneg h0 _
    have hεe : ε ≤ e := by
      rcases h0.eq_or_lt with h2 | h2
      · rw [← h2]
        exact h2 ▸ he0
      · calc ε = ε ^ (1:ℝ) := (Real.rpow_one ε).symm
          _ ≤ e := Real.rpow_le_rpow_of_exponent_ge h2 h1 hh1
    have hroot : √(6 * A * B ^ 2 * (C + 1)) * ε ^ ((1 / 2 : ℝ) ^ (n + 1)) =
        √(6 * A * B ^ 2 * ((C + 1) * e)) := by
      have h2 : √e = ε ^ ((1 / 2 : ℝ) ^ (n + 1)) := by
        rw [he, Real.sqrt_eq_rpow, ← Real.rpow_mul h0, pow_succ]
      have h3 : 6 * A * B ^ 2 * ((C + 1) * e) = 6 * A * B ^ 2 * (C + 1) * e := by ring
      rw [h3, Real.sqrt_mul (show 0 ≤ 6 * A * B ^ 2 * (C + 1) by positivity) e, h2]
    rw [hroot]
    set E := (C + 1) * e with hEd
    have hE0 : 0 ≤ E := by positivity
    have hCE : C * e ≤ E := by rw [hEd]; linarith
    have hεE : ε ≤ E := by
      rw [hEd]
      linarith [mul_nonneg hC he0]
    rcases Multiset.empty_or_exists_mem P with rfl | ⟨a, ha⟩
    · have hM : M = 0 := Multiset.card_eq_zero.mp (by simpa using hP.symm)
      rw [hM, gap_zero, abs_zero]
      positivity
    rcases Multiset.empty_or_exists_mem P' with rfl | ⟨b, hb⟩
    · have hM : M' = 0 := Multiset.card_eq_zero.mp (by simpa using hP'.symm)
      rw [hM, gap_empty, abs_zero]
      positivity
    have p1 := Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha⟩
    have p2 := Multiset.card_pos_iff_exists_mem.mpr ⟨b, hb⟩
    obtain ⟨c, hcM⟩ := Multiset.card_pos_iff_exists_mem.mp (hP ▸ p1)
    obtain ⟨d, hdM⟩ := Multiset.card_pos_iff_exists_mem.mp (hP' ▸ p2)
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hcM
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hdM
    rw [Multiset.card_cons] at hP hP'
    set z := |gap i j ν P P' (c ::ₘ M) (d ::ₘ M')| with hz
    rcases (abs_nonneg (gap i j ν P P' (c ::ₘ M) (d ::ₘ M'))).eq_or_lt with hz0 | hz0
    · rw [← hz] at hz0
      rw [← hz0]
      positivity
    rw [← hz] at hz0
    have hzB : z ≤ B ^ 2 := by
      have c0 : (P + P').card ≤ l := by rwa [Multiset.card_add]
      obtain ⟨⟨m1, m2⟩, m3, m4⟩ := s.single h hij hK hl c0
      have m5 := s.nonneg h hij
      have m6 := s.le_cap h hij hK hl c0
      have m7 := mul_le_mul m2 m4 m3 (by linarith)
      have m8 := mul_nonneg m1 m3
      have m9 : B ≤ B * B := le_mul_of_one_le_left (by linarith) hB
      rw [hz, gap, sq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have up := s.upper (t := 5 * B ^ 2 * E / z) h hij hK hl h0 hεE (by positivity) hP hP' hc (by
      rintro a Q b Q' rfl rfl
      rw [Multiset.card_cons] at hP hP' hn hc
      rw [Multiset.card_cons] at hn hc
      have lP := Multiset.le_cons_self Q a
      have lP' := Multiset.le_cons_self Q' b
      have lM := Multiset.le_cons_self M c
      have lM' := Multiset.le_cons_self M' d
      have e1 := (ih ε _ _ _ _ h0 h1 (s.mono lP lP' lM lM') (by omega) (by omega) (by omega)
        (by omega)).trans hCE
      have e2 := (ih ε _ _ _ _ h0 h1 (s.mono le_rfl lP' le_rfl lM') (by simp; omega) (by omega)
        (by simp; omega) (by simp; omega)).trans hCE
      have e3 := (ih ε _ _ _ _ h0 h1 (s.mono lP le_rfl lM le_rfl) (by omega) (by simp; omega)
        (by simp; omega) (by simp; omega)).trans hCE
      refine ⟨e1, ?_⟩
      rw [le_div_iff₀ hz0]
      exact s.remove h hij hK hl h0 hεE (by omega) (by omega) e1 e2 e3)
    rw [← hz, ← hA] at up
    refine Real.le_sqrt_of_sq_le ?_
    have h2 : z * z ≤ A * (5 * B ^ 2 * E / z + E) * z := mul_le_mul_of_nonneg_right up hz0.le
    have h3 : A * (5 * B ^ 2 * E / z + E) * z = A * (5 * B ^ 2 * E) + A * E * z := by
      field_simp
    have h4 : A * E * z ≤ A * E * B ^ 2 := mul_le_mul_of_nonneg_left hzB (by positivity)
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
