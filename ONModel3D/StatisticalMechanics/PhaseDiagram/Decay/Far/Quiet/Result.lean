module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet.Potential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Quiet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Interval

/-! At the end of a still interval the bounded windows of a shell have small defects against
the translates of an inner source, arrival/square.md (2). The windows are dominated by a
multiple of a cutoff, whose parts are a Laplace window of a comparable scale, the annuli of
all scales of the interval, a core and a window of small response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window two)
open Combine (IsShell)
open Infrared (scalarLaplace)
open Radial (rad)
open Ratio (defect defectForm defectForm_apply wave step IsSource)
open Ratio.Far (seed isSource_seed half_one)
open Ratio.Trace (slide slide_apply)
open Tensor (point)
open Triangle (cost)
open Triangle.Sector (piece)
open Quiet (core times core_apply Gentle)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The defect of a combination of outer windows. -/
theorem outer_combination (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p : Window}
    (hp : 0 ≤ p) {I : Type*} (S : Finset I) (c : I → ℝ) (f : I → Window) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ k ∈ S, defect i j ν p (f k) (f k) ≤ K) :
    defect i j ν p (∑ k ∈ S, c k • f k) (∑ k ∈ S, c k • f k) ≤ (∑ k ∈ S, |c k|) ^ 2 * K := by
  rw [defect_swap]
  exact defect_combination h hij hp S c f hK fun k hk => (defect_swap p (f k)).symm.trans_le (hf k hk)

theorem sided_state (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Triangle.Sided i j ν :=
  Triangle.sided h hij (Triangle.pair_seam h hij)
    (Triangle.mixed h (Triangle.two_le hij) hij Triangle.smooth (Triangle.spread_half h))

theorem cost_small (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, cost i j ν s l ≤ δ :=
  eventually_atTop.mp ((Triangle.cost_summable h hij s).tendsto_atTop_zero.eventually_le_const hδ)

/-- The Laplace window at a scale beyond a still interval. -/
theorem wave_defect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (Q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m, ∀ p κ e, IsSource p (2 ^ m / 1000) → Combine.Still i j ν κ m n →
      defect i j ν p (wave m) (wave m) ≤ e →
        defect i j ν p (wave (n + Q)) (wave (n + Q)) ≤ 2 * (2 * κ + 2 * e) + δ := by
  obtain ⟨C, s, hC, hs⟩ := Triangle.step_defect h hij (Triangle.pair_seam h hij)
  obtain ⟨m₀, hm₀⟩ := cost_small h hij s (δ := δ / (2 * (Q + 1) ^ 2 * (C + 1))) (by positivity)
  refine ⟨m₀, fun m hm n hn p κ e hp hstill he => ?_⟩
  have h1 := still_defect h hij hn hp hstill he
  have h2 : wave (n + Q) = wave n + ∑ l ∈ Ico n (n + Q), (1:ℝ) • step l := by
    simp only [one_smul, step]
    rw [sum_Ico_sub wave (Nat.le_add_right n Q), add_sub_cancel]
  have h3 := outer_combination h hij hp.nonneg (Ico n (n + Q)) (fun _ => (1:ℝ)) step
    (K := C * (δ / (2 * (Q + 1) ^ 2 * (C + 1)))) (by positivity) fun l hl => by
      have hl := (mem_Ico.mp hl).1
      refine (hs l p (hp.mono (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos
        (hn.trans hl))))).trans ?_
      exact mul_le_mul_of_nonneg_left (hm₀ l (hm.trans (hn.trans hl))) hC
  have h4 : (∑ _l ∈ Ico n (n + Q), |(1:ℝ)|) ^ 2 * (C * (δ / (2 * (Q + 1) ^ 2 * (C + 1)))) ≤ δ / 2 := by
    rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, abs_one, nsmul_eq_mul, mul_one]
    have e1 : (Q:ℝ) ^ 2 ≤ (Q + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    calc _ ≤ ((Q:ℝ) + 1) ^ 2 * ((C + 1) * (δ / (2 * (Q + 1) ^ 2 * (C + 1)))) := by gcongr; linarith
      _ = _ := by field_simp
  rw [h2]
  refine (defect_add_le h hij hp.nonneg _ _).trans ?_
  linarith [h3.trans h4]

/-- The annuli of all scales. -/
theorem annuli_defect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (B : ℝ) (T : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (n : ℕ) (p : Window) (u : Site → ℝ),
      IsSource p (2 ^ m / 1000) → Gentle B n u →
        defect i j ν p (∑ l ∈ Ico m (n + T), ∑ t, scalarLaplace (times (piece l t) u))
          (∑ l ∈ Ico m (n + T), ∑ t, scalarLaplace (times (piece l t) u)) ≤ δ := by
  obtain ⟨C, s, l₀, hC, hl⟩ := Quiet.layer h hij (sided_state h hij) B T
  obtain ⟨l₁, hl₁⟩ := cost_small h hij s (δ := δ / ((6 * 2 ^ T) ^ 2 * (C + 1))) (by positivity)
  refine ⟨max l₀ l₁, fun m hm n p u hp hu => ?_⟩
  have hρ (l : ℕ) : (0:ℝ) < 2 ^ l / 2 ^ n := by positivity
  let g (z : ℕ × Fin 6) : Window :=
    ((2:ℝ) ^ z.1 / 2 ^ n)⁻¹ • scalarLaplace (times (piece z.1 z.2) u)
  have he : ∑ l ∈ Ico m (n + T), ∑ t, scalarLaplace (times (piece l t) u) =
      ∑ z ∈ Ico m (n + T) ×ˢ (univ : Finset (Fin 6)), ((2:ℝ) ^ z.1 / 2 ^ n) • g z := by
    rw [sum_product]
    exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => by
      simp only [g]
      rw [smul_smul, mul_inv_cancel₀ (hρ l).ne', one_smul]
  have hg (z : ℕ × Fin 6) (hz : z ∈ Ico m (n + T) ×ˢ (univ : Finset (Fin 6))) :
      defect i j ν p (g z) (g z) ≤ C * (δ / ((6 * 2 ^ T) ^ 2 * (C + 1))) := by
    have h1 := mem_Ico.mp (mem_product.mp hz).1
    refine (hl n z.1 p u z.2 ((le_max_left _ _).trans (hm.trans h1.1)) h1.2.le
      (hp.mono (Nat.div_le_div_right (Nat.pow_le_pow_right two_pos h1.1))) hu).trans ?_
    exact mul_le_mul_of_nonneg_left (hl₁ _ ((le_max_right _ _).trans (hm.trans h1.1))) hC
  have hsum : ∑ z ∈ Ico m (n + T) ×ˢ (univ : Finset (Fin 6)), |(2:ℝ) ^ z.1 / 2 ^ n| ≤ 6 * 2 ^ T := by
    rw [sum_product]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc _ ≤ ∑ l ∈ range (n + T), (2:ℝ) ^ l / 2 ^ n := by
          rw [sum_congr rfl fun l _ => abs_of_pos (hρ l)]
          exact sum_le_sum_of_subset_of_nonneg
            (fun l hl => mem_range.mpr (mem_Ico.mp hl).2) fun l _ _ => (hρ l).le
      _ = ((2:ℝ) ^ (n + T) - 1) / 2 ^ n := by
          rw [← sum_div, geom_sum_eq (by norm_num)]
          norm_num
      _ ≤ (2:ℝ) ^ (n + T) / 2 ^ n := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have key := outer_combination h hij hp.nonneg (Ico m (n + T) ×ˢ (univ : Finset (Fin 6)))
    (fun z => (2:ℝ) ^ z.1 / 2 ^ n) g (by positivity) hg
  rw [he]
  refine key.trans ?_
  calc _ ≤ (6 * 2 ^ T : ℝ) ^ 2 * ((C + 1) * (δ / ((6 * 2 ^ T) ^ 2 * (C + 1)))) := by
        refine mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hsum 2)
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by positivity)
    _ = δ := by field_simp

/-- The defect of a cutoff at the end of a still interval. -/
theorem cutoff_defect (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M m₀ : ℕ, ∀ m ≥ m₀, ∀ n ≥ m + M, Combine.Still i j ν κ m n →
      defect i j ν (seed (2 ^ m / 1000)) (((4:ℝ) ^ (n + q))⁻¹ • core (n + q))
        (((4:ℝ) ^ (n + q))⁻¹ • core (n + q)) ≤ ε := by
  obtain ⟨C, hC, hsplit⟩ := Quiet.exists_split
  obtain ⟨Cc, hCc, hcore⟩ := Quiet.core_defect h hij
  set η := √(ε / 32) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ^ 2 = ε / 32 := Real.sq_sqrt (by positivity)
  obtain ⟨Λ, hΛ⟩ := pow_unbounded_of_one_lt (12000000 * C / η) (by norm_num : (1:ℝ) < 2)
  obtain ⟨B, hB, hsplit⟩ := hsplit Λ
  set δ := ε / (320 * (B ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨m₁, h1⟩ := wave_defect h hij (q + (Λ + 3)) hδ0
  obtain ⟨m₂, h2⟩ := annuli_defect h hij B (Λ + 3) (δ := ε / 32) (by positivity)
  obtain ⟨m₃, h3⟩ := eventually_atTop.mp (seed_defect hN h hij hq hδ0)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (Cc * 2 ^ (Λ + 3) * B / η) (by norm_num : (1:ℝ) < 2)
  refine ⟨δ, hδ0, M, max m₁ (max m₂ m₃), fun m hm n hn hstill => ?_⟩
  have hp : IsSource (seed (2 ^ m / 1000)) (2 ^ m / 1000) := isSource_seed _
  set p := seed (2 ^ m / 1000)
  have hmn : m ≤ n := (Nat.le_add_right _ _).trans hn
  obtain ⟨c, u, E, hc, hu, hE, hEb, he⟩ := hsplit (n + q) m (by omega)
  -- the Laplace window
  have d1 : defect i j ν p (c • wave (n + q + (Λ + 3))) (c • wave (n + q + (Λ + 3))) ≤ ε / 32 := by
    have h4 := h1 m ((le_max_left _ _).trans hm) n hmn p δ δ hp hstill
      (h3 m (((le_max_right _ _).trans (le_max_right _ _)).trans hm))
    rw [defect_scale, show n + q + (Λ + 3) = n + (q + (Λ + 3)) by ring]
    have h5 : c ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have h6 := positive h hij p (wave (n + (q + (Λ + 3)))) hp.nonneg
    calc _ ≤ (B ^ 2 + 1) * (2 * (2 * δ + 2 * δ) + δ) :=
          mul_le_mul (by linarith) h4 h6 (by positivity)
      _ = 9 * ε / 320 := by rw [hδ]; field_simp; ring
      _ ≤ _ := by linarith
  -- the core
  have d2 : defect i j ν p (scalarLaplace (times (core m) u))
      (scalarLaplace (times (core m) u)) ≤ ε / 32 := by
    refine (hcore (n + q) m _ p B (Λ + 3) u (by omega) hp (Nat.div_le_self _ _) hu).trans ?_
    rw [← hη2]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h4 : (2:ℝ) ^ m * 2 ^ M ≤ 2 ^ (n + q) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : Cc * 2 ^ (Λ + 3) * B ≤ 2 ^ M * η := ((div_lt_iff₀ hη0).mp hM).le
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    calc _ ≤ 2 ^ M * η * 2 ^ m := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = η * (2 ^ m * 2 ^ M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hη0.le
  have d3 := h2 m (((le_max_left _ _).trans (le_max_right _ _)).trans hm) (n + q) p u hp hu
  -- the window of small response
  have d4 : defect i j ν p E E ≤ ε / 32 := by
    refine (Quiet.defect_box h hij hp ((Nat.div_le_self _ _).trans
      (Nat.pow_le_pow_right two_pos (by omega))) (by positivity) hE hEb).trans ?_
    rw [← hη2]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h4 : 750000 * (C / (8 ^ Λ * 4 ^ (n + q))) * (4:ℝ) ^ (n + q + Λ + 2) =
        12000000 * C / 2 ^ Λ := by
      have e1 : (4:ℝ) ^ (n + q + Λ + 2) = 4 ^ (n + q) * 4 ^ Λ * 16 := by
        rw [pow_add _ _ 2, pow_add _ (n + q) Λ]
        norm_num
      rw [e1, show (8:ℝ) ^ Λ = 4 ^ Λ * 2 ^ Λ by rw [← mul_pow]; norm_num]
      field_simp
      ring
    rw [h4, div_le_iff₀ (by positivity), mul_comm η]
    exact ((div_lt_iff₀ hη0).mp hΛ).le
  rw [he]
  have g1 := defect_add_le h hij hp.nonneg (c • wave (n + q + (Λ + 3)))
    (scalarLaplace (times (core m) u))
  have g2 := defect_add_le h hij hp.nonneg (c • wave (n + q + (Λ + 3)) +
    scalarLaplace (times (core m) u))
    (∑ l ∈ Ico m (n + q + (Λ + 3)), ∑ t, scalarLaplace (times (piece l t) u))
  have g3 := defect_add_le h hij hp.nonneg (c • wave (n + q + (Λ + 3)) +
    scalarLaplace (times (core m) u) +
    ∑ l ∈ Ico m (n + q + (Λ + 3)), ∑ t, scalarLaplace (times (piece l t) u)) E
  linarith

theorem rad_le_point {r : ℕ} (hr : 0 < r) (z : Site) : (rad z : ℝ) ≤ ‖point r z‖ * r := by
  obtain ⟨k, hk⟩ := Radial.exists_rad z
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have h1 := PiLp.norm_apply_le (point r z) k
  have h2 : ‖point r z k‖ = rad z / r := by
    rw [← hk]
    change ‖(z k : ℝ) / r‖ = _
    rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  rw [h2, div_le_iff₀ hr'] at h1
  exact h1

/-- The defects of the shell windows at the end of a still interval. -/
theorem quiet (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : Quiet i j ν := by
  intro a b C _ A K hK
  obtain ⟨A₀, hA₀, hlim⟩ := Frame.amplitude hN h hij hq
  set q := 2 * (⌈|b|⌉₊ + A)
  have hq2 : 2 * (⌈|b|⌉₊ + A) ≤ 2 ^ q := Nat.lt_two_pow_self.le
  set c := 2 * (2 * |C| / A₀) * 4 ^ q
  have hc : 0 ≤ c := by positivity
  obtain ⟨κ, hκ, M, m₀, hd⟩ := cutoff_defect hN h hij hq q (ε := K / (c ^ 2 + 1)) (by positivity)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually_const_le (half_lt_self hA₀))
  refine ⟨κ, hκ, M, max m₀ R₀, fun m hm n hn hstill w hw y hy => ?_⟩
  have hmn : m ≤ n := (Nat.le_add_right _ _).trans hn
  have h1 := hd m ((le_max_left _ _).trans hm) n hn hstill
  set p := seed (2 ^ m / 1000)
  set H := ((4:ℝ) ^ (n + q))⁻¹ • core (n + q)
  have hback : slide y (slide (-y) w) = w := by
    ext x
    rw [slide_apply, slide_apply, sub_neg_eq_add, sub_add_cancel]
  have h2 : defect i j ν (slide y p) w w = defect i j ν p (slide (-y) w) (slide (-y) w) := by
    conv_lhs => rw [← hback]
    exact defect_slide h.stationary y p _
  have hn1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have ha : A₀ / 2 ≤ ((2 ^ n : ℕ) : ℝ) * axial i j ν (2 ^ n) :=
    hR₀ (2 ^ n) (((le_max_right _ _).trans (hm.trans hmn)).trans Nat.lt_two_pow_self.le)
  have hle : slide (-y) w ≤ c • H := fun x => by
    rw [slide_apply, sub_neg_eq_add, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hx : w (x + y) = 0
    · rw [hx, core_apply]
      exact mul_nonneg hc (mul_nonneg (by positivity) (Ratio.Far.half_nonneg _ x))
    · have h3 : rad (x + y) ≤ ⌈|b|⌉₊ * 2 ^ n := by
        have h4 := (rad_le_point hn1 (x + y)).trans (mul_le_mul_of_nonneg_right
          ((hw.support _ hx).2.trans ((le_abs_self b).trans (Nat.le_ceil _))) (Nat.cast_nonneg _))
        exact_mod_cast h4
      have h5 := Triangle.rad_sub_le (x + y) y
      rw [add_sub_cancel_right] at h5
      have h6 := Radial.mem_box_iff.mp hy
      have h7 : A * 2 ^ m ≤ A * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hmn)
      have h8 : 2 * rad x ≤ 2 ^ (n + q) := by
        rw [pow_add, mul_comm]
        calc rad x * 2 ≤ ((⌈|b|⌉₊ + A) * 2 ^ n) * 2 := Nat.mul_le_mul_right _ (by
              rw [add_mul]
              omega)
          _ = 2 ^ n * (2 * (⌈|b|⌉₊ + A)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hq2
      rw [core_apply, half_one h8]
      refine (hw.height _).trans ?_
      have h9 : (0:ℝ) < 2 ^ n := by positivity
      have e1 : c * (((4:ℝ) ^ (n + q))⁻¹ * (1 / 2)) = |C| / ((2 ^ n) ^ 2 * (A₀ / 2)) := by
        simp only [c]
        rw [pow_add, show (4:ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp
      rw [e1]
      push_cast at ha ⊢
      refine div_le_div₀ (abs_nonneg _) (le_abs_self C) (by positivity) ?_
      calc _ ≤ ((2:ℝ) ^ n) ^ 2 * (2 ^ n * axial i j ν (2 ^ n)) :=
            mul_le_mul_of_nonneg_left ha (by positivity)
        _ = _ := by ring
  have h0 : 0 ≤ slide (-y) w := Ratio.Trace.slide_nonneg _ hw.nonneg
  rw [h2]
  refine (defect_le_scale h hij p h0 hle).trans ?_
  calc _ ≤ c ^ 2 * (K / (c ^ 2 + 1)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    _ ≤ K := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- Two far legs from one outer window, arrival/square.md (2) and arrival/ratio.md. -/
theorem two_leg (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : TwoLeg i j ν :=
  two_leg_of_quiet hN h hij hq (quiet hN h hij hq)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
