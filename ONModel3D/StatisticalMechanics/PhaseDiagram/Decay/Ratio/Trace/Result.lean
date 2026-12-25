module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Model

/-! The Hilbert–Schmidt bound for the reflected readings of net charge one,
arrival/hilbert.md (1), for a boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open Finset Filter MeasureTheory
open Duration (Window window two)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The numerical form of the bound with `lam = n a`. -/
theorem numeric {n : ℕ} {C ε a M : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1)
    (hM : 0 ≤ M) :
    3 * C ^ 2 * (376 + 4 / ε * (n * (M * a ^ 2)) +
        (n * a * 376 + n * (n * (M * a ^ 2)) / (n * a)) / 2 / ε) ≤
      3 * C ^ 2 * (564 + 5 * M) * (1 + n ^ 2 / ε * a) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e1 : (n * a * 376 + n * (n * (M * a ^ 2)) / (n * a)) / 2 / ε =
      (188 + M / 2) * (n * a / ε) := by
    field_simp
    ring
  have e2 : 4 / ε * (n * (M * a ^ 2)) = 4 * M * a * (n * a / ε) := by ring
  have h1 : n * a / ε ≤ n ^ 2 / ε * a := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ha.le) hε.le
    nlinarith
  have h0 : 0 ≤ n * a / ε := by positivity
  rw [e1, e2, mul_assoc (3 * C ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : 4 * M * a * (n * a / ε) ≤ 4 * M * (n * a / ε) :=
    mul_le_mul_of_nonneg_right (by nlinarith) h0
  have h3 : (188 + 5 * M) * (n * a / ε) ≤ (564 + 5 * M) * (n ^ 2 / ε * a) :=
    mul_le_mul (by linarith) h1 h0 (by positivity)
  nlinarith [mul_nonneg hM h0]

/-- arrival/hilbert.md (1). -/
theorem hilbert (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hP : Positive i j ν)
    (hS : Seam i j ν) (hA : Spread ν) (hM : Maximal i j ν) (hB : Near i j ν) :
    Hilbert i j ν := by
  have hN : 2 ≤ N.val := by
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 := Fin.val_ne_of_ne hij
    omega
  have hr := (Growth.reflected h).1
  intro K
  obtain ⟨κ, G, α, hκ, hG, hα, hB⟩ := hB K
  obtain ⟨C, hC, hA⟩ := hA (32 * κ)
  obtain ⟨R, hR, hM⟩ := hM (32 * κ)
  set M := R * (3 * (1 + 2 * K ^ 2) * G) + 1 with hMd
  have hM0 : 0 ≤ M := by positivity
  set Z := 6 * (C * (3 * C ^ 2 * (564 + 5 * M))) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  refine ⟨Z + G + 16 * κ + 1, α / 2, half_pos hα, by
    have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ
    linarith, ?_⟩
  intro p b n m q d c ε hb hp hε hq hd hc
  set D : ℕ := 2 ^ q with hD
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hκ1 : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  have hDr : ((2:ℝ) ^ q) = D := by rw [hD]; push_cast; rfl
  rw [hDr] at hq ⊢
  have hGD : G * b ≤ D := le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hq
  have hbD : 16 * κ * b ≤ D := by
    have : (16 * κ * b : ℝ) ≤ D :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hq
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [range_zero, sum_empty]
      positivity
    · have := hc 0 hm 0 hm
      have h0 : defect i j ν p 0 0 = 0 := by
        simp [defect, two, Duration.windowed, Duration.spread, window]
      simp [h0] at this
  -- the scale of the translations
  set r := D / (16 * κ) with hrd
  have hκ16 : 0 < 16 * κ := by omega
  have hbr : b ≤ r := (Nat.le_div_iff_mul_le hκ16).mpr (by rwa [mul_comm])
  have hr1 : 1 ≤ r := hb.trans hbr
  have hrD : 16 * κ * r ≤ D := Nat.mul_div_le D (16 * κ)
  have hDr' : D ≤ 32 * κ * r := by
    have h1 : D < 16 * κ * (r + 1) := Nat.lt_mul_div_succ D hκ16
    have h2 : 16 * κ * 1 ≤ 16 * κ * r := Nat.mul_le_mul_left _ hr1
    nlinarith
  have hr16 : 16 * r ≤ D := by
    refine le_trans ?_ hrD
    exact Nat.mul_le_mul_right r (by omega)
  have hD1 : 1 ≤ D := by omega
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD1
  -- the small parameter
  set x : ℝ := (b:ℝ) / D with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hD0]
    exact_mod_cast (show b ≤ D by omega)
  set a := x ^ (α / 2) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hx0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one hx0.le hx1 (by positivity)
  have ha2 : x ^ α = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  -- the data of the page
  have hw (t) (ht : t < n) : IsWindow i j ν p b K (d t) := ⟨(hd t ht).1, (hd t ht).2.1, (hd t ht).2.2⟩
  set v : ℕ → ℝ := fun t => two i j ν p (d t) with hv
  set Q : ℕ → ℕ → ℝ := fun t u => defect i j ν p (d t) (d u) with hQd
  have hQ (y : ℕ → ℝ) : 0 ≤ form n Q y := by
    rw [form, ← defect_combination]
    exact hP p _ hp.nonneg
  have hc' : ∀ s < m, ∀ s' < m, (∑ t ∈ range n, ∑ u ∈ range n, c s t * c s' u * Q t u) +
      ε * ∑ t ∈ range n, c s t * c s' t = if s = s' then 1 else 0 := fun s hs s' hs' => by
    rw [← defect_combination]
    exact hc s hs s' hs'
  have hds (s : ℕ) : (∑ t ∈ range n, c s t • d t).support ⊆ box b := by
    classical
    refine Finsupp.support_finsetSum.trans (biUnion_subset.mpr fun t ht => ?_)
    exact Finsupp.support_smul.trans (hd t (mem_range.mp ht)).1
  -- one plane
  have plane (k : Fin 3) (up : Bool) : ∑ s ∈ range m,
      D * echo ν (word i j ν p (∑ t ∈ range n, c s t • d t)) (.axis k) (height up (2 * D)) ≤
        C * (3 * C ^ 2 * (564 + 5 * M) * (1 + n ^ 2 / ε * a)) := by
    obtain ⟨μ, hμ, hh, hU⟩ := hA D r hr1 (by omega) hDr' k up
    obtain ⟨ω, hω⟩ := hS k up (2 * D - 1) ⟨D - 1, by ring⟩
    have hqs : (flat D (4 * r)).support ⊆ box (D / 4) :=
      (flat_support _ _).trans (box_mono (by omega))
    have hsm := small (k := k) (up := up) (q := flat D (4 * r)) hr h hp hqs (by omega) hw
      (fun e he => hB p b D e (flat D (4 * r)) hb hp hGD he (flat_nonneg _ _) (fun y => by
        have hs : 0 < √(D:ℝ) ^ 5 := pow_pos (Real.sqrt_pos.mpr hD0) 5
        rw [flat_apply]
        split_ifs
        · rw [mul_inv_cancel₀ hs.ne']
        · rw [mul_zero]
          exact zero_le_one) ((flat_support _ _).trans (box_mono
            ((Nat.le_div_iff_mul_le hκ).mpr (by nlinarith)))) k up)
    have hGa : 0 ≤ G * x ^ α := by positivity
    have hbox {w : Window} (hw : w.support ⊆ box b) :
        (w.support : Set Site) ⊆ (box (D / 4) : Set Site) :=
      fun y hy => box_mono (by omega) (hw hy)
    have hqs' : ((flat D (4 * r)).support : Set Site) ⊆ (box (D / 4) : Set Site) := fun y hy => hqs hy
    have hK : 0 ≤ 2 * K ^ 2 := by positivity
    have hη : 0 < a ^ 2 := by positivity
    have hT : ∀ t < n, ∀ᶠ L in atTop,
        ∫ A, top r (single p d v t * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ M * a ^ 2 := fun t ht => by
      refine (hM D r hr1 hr16 hDr' k up ω hω _ (graded_product (graded_single (u := v)
        (hbox hp.support) (hbox (hd t ht).1)) hqs') _ hη).mono fun L hL => hL.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hsm.1 t ht) hR
      have h2 : R * (G * x ^ α) ≤ R * (3 * (1 + 2 * K ^ 2) * G * a ^ 2) := by
        rw [← ha2]
        refine mul_le_mul_of_nonneg_left ?_ hR
        nlinarith [mul_nonneg hK hGa]
      rw [hMd]
      linarith
    have hE : ∀ t < n, ∀ u < n, ∀ᶠ L in atTop,
        ∫ A, top r (mixed p d v Q t u * leg (flat D (4 * r))) A ^ 2 ∂ω L ≤ M * a ^ 2 :=
      fun t ht u hu => by
      refine (hM D r hr1 hr16 hDr' k up ω hω _ (graded_product (graded_mixed (u := v) (Q := Q)
        (hbox hp.support) (hbox (hd t ht).1) (hbox (hd u hu).1)) hqs') _ hη).mono
          fun L hL => hL.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hsm.2 t ht u hu) hR
      rw [ha2] at h1
      rw [hMd]
      linarith
    have hdir := direction (lam := n * a) h hN hω hr1 hr16 hC hbr hp hμ hh
      (fun t ht => (hd t ht).1) hε (by positivity) hQ hc' hT hE
    have hnum := numeric (C := C) hn hε ha0 ha1 hM0
    calc _ ≤ ∑ s ∈ range m, D * (C * reflected i j ν k (height up (2 * D - 1))
          (blur μ (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v)))
          (blur μ (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v)))) := by
          refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ hD0.le
          have h1 := hU (word i j ν p (∑ t ∈ range n, c s t • d t)) (continuous_word i j ν p _)
            (fun σ τ hστ => by
              have h2 : Set.EqOn σ τ (box b : Set Site) :=
                fun y hy => hστ y (box_mono (by omega) hy)
              rw [word, word, window_local p (by exact_mod_cast hp.support) h2,
                window_local _ (by exact_mod_cast hds s) h2])
          rw [echo_spread, two_combination] at h1
          exact h1
      _ = C * ∑ s ∈ range m, D * reflected i j ν k (height up (2 * D - 1))
          (blur μ (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v)))
          (blur μ (centred p (∑ t ∈ range n, c s t • d t) (pair n (c s) v))) := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdir.trans hnum) hC
  have hsum : ∑ s ∈ range m, sixfold ν (word i j ν p (∑ t ∈ range n, c s t • d t)) D =
      ∑ k : Fin 3, ((∑ s ∈ range m,
        D * echo ν (word i j ν p (∑ t ∈ range n, c s t • d t)) (.axis k) (height false (2 * D))) +
        ∑ s ∈ range m,
        D * echo ν (word i j ν p (∑ t ∈ range n, c s t • d t)) (.axis k) (height true (2 * D))) := by
    simp only [sixfold, mul_sum, mul_add, sum_add_distrib]
    rw [sum_comm]
    congr 1
    rw [sum_comm]
    rfl
  have hY : 0 ≤ 1 + (n:ℝ) ^ 2 / ε * a := by positivity
  rw [hsum]
  calc _ ≤ ∑ _k : Fin 3, (C * (3 * C ^ 2 * (564 + 5 * M) * (1 + n ^ 2 / ε * a)) +
        C * (3 * C ^ 2 * (564 + 5 * M) * (1 + n ^ 2 / ε * a))) :=
        sum_le_sum fun k _ => add_le_add (plane k false) (plane k true)
    _ = Z * (1 + n ^ 2 / ε * a) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hZ]
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
