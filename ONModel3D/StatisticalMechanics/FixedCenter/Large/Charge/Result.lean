module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Growth
import Mathlib.Algebra.Order.Floor.Semiring

/-! The comparison of the curvature at a transverse frequency with the pressure
increase of a larger constant rotation, continuity/smooth-charge.md, lines
11–19 and 141–173. It holds for every even number of orthogonal planes, in
particular for 426 planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open LeeYang Filter Spectrum
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem wave_eq_time (n M q : ℕ) : Large.wave n M q = timeTable fun x : Prism n M =>
    2 * Real.cos (Real.pi * x.2.1.val / q) * Real.cos (Real.pi * x.2.2.val / q) := rfl

theorem stiffness_le (hβ : 0 ≤ β) (hij : i ≠ j) (n M q : ℕ) [NeZero n] [NeZero M] :
    stiffness β i j n M q ≤ 4 * β := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [stiffness, div_le_iff₀ (by positivity), wave_eq_time, curvature_time]
  let α : Prism n M → ℝ := fun x =>
    2 * Real.cos (Real.pi * x.2.1.val / q) * Real.cos (Real.pi * x.2.2.val / q)
  have h1 : ∑ x, α x^2 ≤ 4 * (n * M^2) := by
    have hb (x : Prism n M) : α x^2 ≤ 4 := by
      have ha (y : ℝ) : Real.cos y^2 ≤ 1 := Real.cos_sq_le_one y
      have he : α x^2 = 4 * (Real.cos (Real.pi * x.2.1.val / q)^2 *
          Real.cos (Real.pi * x.2.2.val / q)^2) := by
        unfold α
        ring
      rw [he]
      have := (mul_le_mul (ha (Real.pi * x.2.1.val / q)) (ha (Real.pi * x.2.2.val / q))
        (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
      linarith only [this]
    refine (Finset.sum_le_sum fun x _ => hb x).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have h2 := mul_le_mul_of_nonneg_left (corr_form_nonneg (N := N) (β := β) (i := i) (j := j) α)
    (sq_nonneg β)
  have h3 : β * contactMean β (prismMap n M) i j * ∑ x, α x^2 ≤ β * (4 * (n * M^2)) := by
    have h0 : 0 ≤ ∑ x, α x^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ ≤ β * 1 * ∑ x, α x^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (contactMean_le hij) hβ) h0
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left h1 hβ
  rw [mul_zero] at h2
  change β * contactMean β (prismMap n M) i j * ∑ x, α x^2 -
    β^2 * ∑ x, ∑ y, α x * α y * corr β (prismMap n M) i j (y-x) ≤ _
  linarith only [h2, h3]

theorem stiffness_nonneg (hβ : 0 ≤ β) (hij : i ≠ j) (n M q : ℕ) [NeZero n] [NeZero M] :
    0 ≤ stiffness β i j n M q :=
  div_nonneg (Plane.torusCurvature_nonneg hβ hij _ _) (by positivity)

/-- The comparison with explicit widths of the boundary layer and of the
convexity which is spent. -/
theorem stiffness_growth_pairs {r : ℕ} (hr : 2 ∣ r) (hr0 : 0 < r) (hN : 2 * r ≤ N.val)
    (hβ : 0 ≤ β) (hij : i ≠ j) {M q d : ℕ} [NeZero M]
    (hq : 2 ≤ q) (hd : 0 < d) (hdq : 4 * d ≤ q) (hM : 2 * q ∣ M) {η b : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hb : 0 < b) (hb1 : b < 1) :
    ∃ C : ℝ, ∀ m : ℕ, r * stiffness β i j (m+2) M q * ((1 - b)^2 * (1 - 4 * d / q)) ≤
      (1 - b) * rate β i j M η + 15 * β * Real.pi^2 / (b * (q * d) * η^2) + C / (m + 2) := by
  have hM0 : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let T : ZMod M × ZMod M → Turn N := fun _ => (pairs r hN).turn
  let W := sectionPotential N β M
  let g := reducedTable (M := M) q d ((1 - b) * η)
  let L := Real.log (level β T g W)
  let L₀ := Real.log (level β T 0 W)
  let c := Real.log (cycle (prior (ZMod M × ZMod M) N) (layerKernel β T g W) 0)
  let D := (1 - b) * (η^2 / 2 * M^2 * rate β i j M η) + 15 * β * Real.pi^2 * M^2 / (2 * b * (q * d))
  have hR : 0 ≤ rate β i j M η := (rateBounded hβ hij M η hη hη1).1
  have hD : 0 ≤ D := add_nonneg (mul_nonneg (sub_nonneg.mpr hb1.le) (by positivity)) (by positivity)
  have hL : L - L₀ ≤ D := log_level_pairs hr hr0 hN hβ hij (by omega) hd hM hη hb hb1
  refine ⟨2 * |c - 2 * L₀| / (η^2 * M^2), fun m => ?_⟩
  have hn : (0:ℝ) < (m:ℝ) + 2 := by positivity
  have h1 := curvature_pairs_le hN hβ hij M m g
  have h2 : Real.log (cycle (prior (ZMod M × ZMod M) N) (layerKernel β T g W) m) ≤ m * L + c :=
    log_cycle_le hβ T g W m
  have h3 : ((m:ℝ) + 2) * L₀ ≤
      Real.log (cycle (prior (ZMod M × ZMod M) N) (layerKernel β T 0 W) m) :=
    log_cycle_ge hβ T 0 W m
  have h4 := stiffness_oddSection_le (n := m+2) hβ hij hq hM g
    (fun x => (reducedTable_period (by omega) hM _ x).1)
    (fun x => (reducedTable_period (by omega) hM _ x).2)
  have h5 := sum_oddSection_ge (M := M) (by omega : 0 < q) hd hdq hM ((1 - b) * η)
  have hS := stiffness_nonneg (N := N) hβ hij (m+2) M q
  let S := stiffness β i j (m+2) M q
  let A := (1 - b)^2 * (1 - 4 * (d:ℝ) / q)
  have h6 : (r:ℝ) / 2 * (S * (((m:ℝ) + 2) * (η^2 * M^2 * A))) ≤ ((m:ℝ) + 2) * D + |c - 2 * L₀| := by
    have h7 : S * (((m:ℝ) + 2) * (η^2 * M^2 * A)) ≤
        torusCurvature β (prismMap (m+2) M) i j (lateralTable g) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hS) h4
      push_cast
      refine mul_le_mul_of_nonneg_left ?_ hn.le
      refine le_trans (le_of_eq ?_) h5
      unfold A
      ring
    have h8 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) m)
    have h9 := le_abs_self (c - 2 * L₀)
    have h10 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ (r:ℝ) / 2)
    change (r:ℝ) / 2 * torusCurvature β (prismMap (m+2) M) i j (lateralTable g) ≤
      Real.log (cycle (prior (ZMod M × ZMod M) N) (layerKernel β T g W) m) -
        Real.log (cycle (prior (ZMod M × ZMod M) N) (layerKernel β T 0 W) m) at h1
    linarith only [h1, h2, h3, h8, h9, h10, hD]
  have hk : 0 < ((m:ℝ) + 2) * (η^2 * M^2) := by positivity
  refine le_of_mul_le_mul_right ?_ hk
  calc
    r * S * A * (((m:ℝ) + 2) * (η^2 * M^2)) =
        2 * ((r:ℝ) / 2 * (S * (((m:ℝ) + 2) * (η^2 * M^2 * A)))) := by ring
    _ ≤ 2 * (((m:ℝ) + 2) * D + |c - 2 * L₀|) := mul_le_mul_of_nonneg_left h6 two_pos.le
    _ = _ := by
      unfold D
      field_simp

/-- The comparison with explicit widths of the boundary layer and of the
convexity which is spent. -/
theorem stiffness_growth (hN : 852 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j) {M q d : ℕ} [NeZero M]
    (hq : 2 ≤ q) (hd : 0 < d) (hdq : 4 * d ≤ q) (hM : 2 * q ∣ M) {η b : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hb : 0 < b) (hb1 : b < 1) :
    ∃ C : ℝ, ∀ m : ℕ, 426 * stiffness β i j (m+2) M q * ((1 - b)^2 * (1 - 4 * d / q)) ≤
      (1 - b) * rate β i j M η + 15 * β * Real.pi^2 / (b * (q * d) * η^2) + C / (m + 2) := by
  exact_mod_cast stiffness_growth_pairs (r := 426) ⟨213, rfl⟩ (by norm_num) hN hβ hij hq hd hdq hM
    hη hη1 hb hb1

theorem side_tendsto : Tendsto (fun m => ((side m - 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat 2).comp tendsto_side)

/-- The constant in the comparison of `r` planes with one plane. -/
def mergeConstant (r : ℕ) (β : ℝ) : ℝ := 30720 * β * Real.pi^2 + 16384 * r * β

/-- The curvatures of an even number of orthogonal planes are controlled
together by a single plane at a larger rotation. No assumption on the
magnetization is needed. -/
theorem stiffness_pairs_le {r : ℕ} (hr : 2 ∣ r) (hr0 : 0 < r) (hN : 2 * r ≤ N.val) (hβ : 0 ≤ β)
    (hij : i ≠ j) {M q : ℕ} [NeZero M] {η ε ε' : ℝ} (hq : 1 ≤ q) (hM : 2 * q ∣ M) (hη : 0 < η)
    (hη1 : η ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1/4) (hε' : 0 < ε') : ∀ᶠ m in atTop,
      r * stiffness β i j (side m) M q ≤
        (1 + ε) * rate β i j M η + mergeConstant r β / (ε^2 * (q * η)^2) + ε' := by
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hR : 0 ≤ rate β i j M η := (rateBounded hβ hij M η hη hη1).1
  let X := ε^2 * (q * η)^2
  have hX : 0 < X := by positivity
  have hsplit : mergeConstant r β / X =
      30720 * β * Real.pi^2 / X + 16384 * r * β / X := add_div _ _ _
  have hp1 : 0 ≤ 30720 * β * Real.pi^2 / X := by positivity
  have hp2 : 0 ≤ 16384 * r * β / X := by positivity
  rcases lt_or_ge (ε * q) 64 with hs | hs
  · refine Eventually.of_forall fun m => ?_
    have h1 : X ≤ 4096 := by
      have h2 : ε * q * η ≤ 64 := (mul_le_of_le_one_right (by positivity) hη1).trans hs.le
      calc
        X = (ε * q * η)^2 := by unfold X; ring
        _ ≤ 64^2 := pow_le_pow_left₀ (by positivity) h2 2
        _ = 4096 := by norm_num
    have h3 : 4 * (r * β) ≤ 16384 * r * β / X := by
      rw [le_div_iff₀ hX]
      nlinarith only [h1, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hβ)
        (sub_nonneg.mpr h1)]
    have h4 := mul_le_mul_of_nonneg_left (stiffness_le (N := N) hβ hij (side m) M q)
      (Nat.cast_nonneg (α := ℝ) r)
    change _ ≤ _ + mergeConstant r β / X + ε'
    have h5 : 0 ≤ (1 + ε) * rate β i j M η := by positivity
    linarith only [h3, h4, h5, hsplit, hp1, hε']
  · let d := ⌊ε * q / 64⌋₊
    have hd1 : 1 ≤ ε * q / 64 := (one_le_div (by norm_num)).mpr hs
    have hd : 0 < d := Nat.floor_pos.mpr hd1
    have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
    have hdle : (d:ℝ) ≤ ε * q / 64 := Nat.floor_le (by positivity)
    have hdge : ε * q / 128 ≤ d := by
      have h1 := Nat.lt_floor_add_one (ε * q / 64)
      have h2 : (1:ℝ) ≤ d := by exact_mod_cast hd
      change ε * q / 64 < (d:ℝ) + 1 at h1
      linarith only [h1, h2]
    have hdq : 4 * d ≤ q := by
      have h1 : (4:ℝ) * d ≤ q := by nlinarith only [hdle, hε1, hq0]
      exact_mod_cast h1
    have hq2 : 2 ≤ q := by omega
    let b := ε / 8
    have hb : 0 < b := by positivity
    have hb1 : b < 1 := by
      change ε / 8 < 1
      linarith only [hε1]
    obtain ⟨C, hC⟩ := stiffness_growth_pairs hr hr0 hN hβ hij (M := M) hq2 hd hdq hM hη hη1 hb hb1
    let A := (1 - b)^2 * (1 - 4 * (d:ℝ) / q)
    have hdr : 4 * (d:ℝ) / q ≤ ε / 16 := by
      rw [div_le_iff₀ hq0]
      linarith only [hdle]
    have hdr0 : 0 ≤ 4 * (d:ℝ) / q := by positivity
    have hB : 1 ≤ (1 + ε) * ((1 - b) * (1 - 4 * (d:ℝ) / q)) := by
      have h1 : 1 - 3 * ε / 16 ≤ (1 - b) * (1 - 4 * (d:ℝ) / q) := by
        change _ ≤ (1 - ε / 8) * (1 - 4 * (d:ℝ) / q)
        nlinarith only [hdr, hdr0, hε]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + ε)
      nlinarith only [h2, hε, hε1]
    have hA : 1 / 2 ≤ A := by
      have h1 : (31:ℝ)/32 ≤ 1 - b := by
        change _ ≤ 1 - ε / 8
        linarith only [hε1]
      have h2 : (63:ℝ)/64 ≤ 1 - 4 * (d:ℝ) / q := by linarith only [hdr, hε1]
      calc
        (1:ℝ)/2 ≤ (31/32)^2 * (63/64) := by norm_num
        _ ≤ A := mul_le_mul (pow_le_pow_left₀ (by norm_num) h1 2) h2 (by norm_num) (sq_nonneg _)
    have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
    have hE : 15 * β * Real.pi^2 / (b * (q * d) * η^2) ≤ 15360 * β * Real.pi^2 / X := by
      have h1 : X / 1024 ≤ b * (q * d) * η^2 := by
        have h2 := mul_le_mul_of_nonneg_left hdge (by positivity : 0 ≤ ε / 8 * q * η^2)
        change ε^2 * (q * η)^2 / 1024 ≤ ε / 8 * (q * d) * η^2
        linarith only [h2]
      calc
        _ ≤ 15 * β * Real.pi^2 / (X / 1024) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h1
        _ = _ := by
          field_simp
          ring
    have ht : Tendsto (fun m => 2 * |C| / (((side m - 2 : ℕ) : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ side_tendsto)
    filter_upwards [ht.eventually (gt_mem_nhds hε')] with m hm
    let k := side m - 2
    have hk : side m = k + 2 := by
      have h1 : 1 ≤ m.factorial := Nat.factorial_pos m
      unfold k side
      omega
    have hS : stiffness β i j (side m) M q = stiffness β i j (k+2) M q := by
      have h (n : ℕ) (hn : NeZero n) (he : n = k + 2) :
          stiffness β i j n M q = stiffness β i j (k+2) M q := by
        subst he
        rfl
      exact h _ _ hk
    have h1 := hC k
    have hS0 := stiffness_nonneg (N := N) hβ hij (k+2) M q
    change r * stiffness β i j (k+2) M q * A ≤ _ at h1
    have hn : (0:ℝ) < (k:ℝ) + 2 := by positivity
    have h2 : C / ((k:ℝ) + 2) ≤ |C| / ((k:ℝ) + 2) :=
      div_le_div_of_nonneg_right (le_abs_self C) hn.le
    change 2 * |C| / ((k:ℝ) + 2) < ε' at hm
    rw [mul_div_assoc] at hm
    have h3 : (1 - b) * rate β i j M η ≤ A * ((1 + ε) * rate β i j M η) := by
      have h4 := mul_le_mul_of_nonneg_left hB (mul_nonneg (sub_nonneg.mpr hb1.le) hR)
      have h5 : (1 - b) * rate β i j M η * ((1 + ε) * ((1 - b) * (1 - 4 * (d:ℝ) / q))) =
          A * ((1 + ε) * rate β i j M η) := by
        unfold A
        ring
      rw [mul_one, h5] at h4
      exact h4
    rw [hS]
    change _ ≤ _ + mergeConstant r β / X + ε'
    rw [hsplit]
    refine le_of_mul_le_mul_right ?_ hA0
    have h6 : 30720 * β * Real.pi^2 / X = 2 * (15360 * β * Real.pi^2 / X) := by ring
    have hp3 : 0 ≤ 15360 * β * Real.pi^2 / X := by positivity
    have hp4 : 0 ≤ |C| / ((k:ℝ) + 2) := by positivity
    rw [h6]
    have h7 := mul_le_mul_of_nonneg_right hA hp3
    have h8 := mul_le_mul_of_nonneg_right hA hp4
    have h9 := mul_nonneg hA0.le hp2
    have h10 := mul_le_mul_of_nonneg_left hm.le hA0.le
    calc
      _ ≤ _ := h1
      _ ≤ A * ((1 + ε) * rate β i j M η) + 15360 * β * Real.pi^2 / X + |C| / ((k:ℝ) + 2) := by
        linarith only [h2, h3, hE]
      _ ≤ _ := by linarith only [h7, h8, h9, h10]

/-- The curvatures of 426 orthogonal planes are controlled together by a single
plane at a larger rotation. No assumption on the magnetization is needed. -/
theorem chargeBound (hN : 852 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j) : ChargeBound β i j := by
  refine ⟨mergeConstant 426 β, ?_⟩
  intro M _ q η ε hq hM hη hη1 hε hε1 ε' hε'
  exact_mod_cast stiffness_pairs_le (r := 426) ⟨213, rfl⟩ (by norm_num) hN hβ hij hq hM hη hη1
    hε hε1 hε'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
