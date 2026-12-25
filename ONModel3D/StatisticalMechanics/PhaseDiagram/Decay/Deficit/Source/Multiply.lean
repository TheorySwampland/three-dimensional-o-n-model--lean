module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Size

/-! Multiplication by a bounded observable of a slab between two mirrors is bounded by its
supremum from the seminorm of the upper mirror to that of the lower one,
positive/highpass.md. The page composes transfer operators and uses the Markov property of
the layers. Here the doubling of the slab by reflections gives the same bound, for every
mirror and without this property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {k a b : ℤ}
  {W W' Z X : SpinConfiguration N → ℝ} {M A : ℝ}

/-- A continuous observable of finitely many sites between two levels. -/
structure Within (n : Normal) (a b : ℤ) (F : SpinConfiguration N → ℝ) : Prop where
  continuous : Continuous F
  support : ∃ S : Finset Site, DependsOn F S ∧ ∀ x ∈ S, a ≤ n.ht x ∧ n.ht x ≤ b

theorem Within.above (h : Within n a b W) : Above n a W := by
  obtain ⟨S, hS, hk⟩ := h.support
  exact ⟨h.continuous, S, hS, fun x hx => (hk x hx).1⟩

theorem Within.mono {a' b' : ℤ} (h : Within n a b W) (ha : a' ≤ a) (hb : b ≤ b') :
    Within n a' b' W := by
  obtain ⟨S, hS, hk⟩ := h.support
  exact ⟨h.continuous, S, hS, fun x hx => ⟨ha.trans (hk x hx).1, (hk x hx).2.trans hb⟩⟩

theorem depends_mul {S T : Set Site} (hF : DependsOn W S) (hG : DependsOn W' T) :
    DependsOn (W * W') (S ∪ T) := fun _ _ h =>
  congrArg₂ (· * ·) (hF fun x hx => h x (.inl hx)) (hG fun x hx => h x (.inr hx))

theorem Within.mul (h : Within n a b W) (h' : Within n a b W') : Within n a b (W * W') := by
  classical
  obtain ⟨S, hS, hk⟩ := h.support
  obtain ⟨T, hT, hl⟩ := h'.support
  refine ⟨h.continuous.mul h'.continuous, S ∪ T, by simpa using depends_mul hS hT, fun x hx => ?_⟩
  exact (Finset.mem_union.mp hx).elim (hk x) (hl x)

theorem above_mul (h : Above n k W) (h' : Above n k W') : Above n k (W * W') := by
  classical
  obtain ⟨S, hS, hk⟩ := h.support
  obtain ⟨T, hT, hl⟩ := h'.support
  refine ⟨h.continuous.mul h'.continuous, S ∪ T, by simpa using depends_mul hS hT, fun x hx => ?_⟩
  exact (Finset.mem_union.mp hx).elim (hk x) (hl x)

/-- The reflection of an observable in one mirror. -/
def reflect (n : Normal) (k : ℤ) (F : SpinConfiguration N → ℝ) : SpinConfiguration N → ℝ :=
  fun σ => F (σ ∘ n.mirror k)

theorem reflect_reflect (n : Normal) (k : ℤ) (F : SpinConfiguration N → ℝ) :
    reflect n k (reflect n k F) = F := funext fun σ => by
  simp only [reflect, comp_mirror]

theorem depends_reflect {S : Finset Site} (hF : DependsOn W S) (n : Normal) (k : ℤ) :
    DependsOn (reflect n k W) (S.image (n.mirror k) : Finset Site) := fun _ _ h =>
  hF fun _ hx => h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))

theorem Within.reflect (h : Within n a b W) (k : ℤ) :
    Within n (2 * k - b) (2 * k - a) (reflect n k W) := by
  classical
  obtain ⟨S, hS, hk⟩ := h.support
  refine ⟨continuous_mirror h.continuous n k, _, depends_reflect hS n k, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have := hk y hy
  rw [n.ht_mirror]
  omega

/-- The paired reflections of an upper observable with a doubled slab between them. -/
def doubled (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (W Z : SpinConfiguration N → ℝ) : ℝ := ∫ σ, W σ * (Z σ * reflect n k Z σ) ∂ν.toMeasure

/-- One reflection in the upper mirror doubles the slab. -/
theorem doubled_step (hr : IsReflectionPositiveState ν.toMeasure) (hk : k ≤ b)
    (hW : Within n (2 * k - b) b W) (hZ : Above n b Z) :
    doubled ν n k W Z ^ 2 ≤ form ν n b Z Z *
      doubled ν n (2 * k - b) (reflect n k (W * reflect n b W)) Z := by
  classical
  let Y := W * reflect n k Z
  obtain ⟨S, hS, hs⟩ := hZ.support
  have hY : Above n b (reflect n b Y) := by
    obtain ⟨T, hT, ht⟩ := hW.support
    have h1 : DependsOn Y (T ∪ S.image (n.mirror k) : Finset Site) := by
      simpa using depends_mul hT (depends_reflect hS n k)
    refine ⟨continuous_mirror (hW.continuous.mul (continuous_mirror hZ.continuous n k)) n b, _,
      depends_reflect h1 n b, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [n.ht_mirror]
    rcases Finset.mem_union.mp hy with hy | hy
    · have := ht y hy
      omega
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have := hs z hz
      rw [n.ht_mirror]
      omega
  have h1 := form_sq_le hr hZ hY
  have h2 : form ν n b Z (reflect n b Y) = doubled ν n k W Z := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [reflect, comp_mirror, Y, Pi.mul_apply]
    ring
  have hc : Continuous fun σ => reflect n b Y σ * Y σ :=
    hY.continuous.mul (hW.continuous.mul (continuous_mirror hZ.continuous n k))
  have h3 : form ν n b (reflect n b Y) (reflect n b Y) =
      doubled ν n (2 * k - b) (reflect n k (W * reflect n b W)) Z := by
    have h4 : form ν n b (reflect n b Y) (reflect n b Y) = ∫ σ, reflect n b Y σ * Y σ ∂ν.toMeasure :=
      integral_congr_ae (.of_forall fun σ => by simp only [reflect, comp_mirror])
    rw [h4, ← integral_preserving (n.mirror_preserving hr k) hc]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h5 : ((σ ∘ n.mirror k) ∘ n.mirror b) ∘ n.mirror k = σ ∘ n.mirror (2 * k - b) := by
      funext x
      simp only [Function.comp_apply]
      congr 1
      simp only [Normal.mirror, map_add, map_zsmul, n.ht_v, smul_eq_mul]
      module
    simp only [reflect, Y, Pi.mul_apply, comp_mirror, h5]
    ring
  rwa [h2, h3] at h1

theorem reflect_bound (h : ∀ σ, |W σ| ≤ M) (n : Normal) (k : ℤ) (σ : SpinConfiguration N) :
    |reflect n k W σ| ≤ M := h _

theorem doubled_power (hr : IsReflectionPositiveState ν.toMeasure) (hZ : Above n b Z)
    (hA : ∀ σ, |Z σ| ≤ A) (m : ℕ) : ∀ {k : ℤ} {M : ℝ} {W : SpinConfiguration N → ℝ}, k ≤ b →
      Within n (2 * k - b) b W → (∀ σ, |W σ| ≤ M) →
        |doubled ν n k W Z| ^ 2 ^ m ≤ form ν n b Z Z ^ (2 ^ m - 1) * (M ^ 2 ^ m * A ^ 2) := by
  have hf := form_nonneg hr hZ
  induction m with
  | zero =>
    intro k M W _ _ hM
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ν.toMeasure.nonempty_of_neZero.some)
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA ν.toMeasure.nonempty_of_neZero.some)
    have h1 := norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
      (f := fun σ => W σ * (Z σ * reflect n k Z σ)) (C := M * A ^ 2) (.of_forall fun σ => by
        rw [norm_mul, norm_mul, sq]
        exact mul_le_mul (hM _) (mul_le_mul (hA _) (hA _) (norm_nonneg _) hA0) (by positivity) hM0)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1
    simpa [doubled] using h1
  | succ m ih =>
    intro k M W hk hW hM
    have h1 := doubled_step hr hk hW hZ
    have h2 := ih (k := 2 * k - b) (M := M * M) (W := reflect n k (W * reflect n b W)) (by omega) (by
      have h3 := ((hW.mono (a' := 2 * k - b) (b' := 2 * b - (2 * k - b)) le_rfl (by omega)).mul
        ((hW.reflect b).mono (by omega) le_rfl)).reflect k
      exact h3.mono (by omega) (by omega)) fun σ => by
        change |W _ * reflect n b W _| ≤ _
        rw [abs_mul]
        exact mul_le_mul (hM _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hM σ))
    have h4 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    calc |doubled ν n k W Z| ^ 2 ^ (m + 1) = (doubled ν n k W Z ^ 2) ^ 2 ^ m := by
          rw [pow_succ', pow_mul, sq_abs]
      _ ≤ (form ν n b Z Z * |doubled ν n (2 * k - b) (reflect n k (W * reflect n b W)) Z|) ^ 2 ^ m :=
          pow_le_pow_left₀ (sq_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hf)) _
      _ ≤ form ν n b Z Z ^ 2 ^ m * (form ν n b Z Z ^ (2 ^ m - 1) * ((M * M) ^ 2 ^ m * A ^ 2)) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hf _)
      _ = _ := by
          rw [← mul_assoc, ← pow_add, show 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 by omega, ← sq,
            ← pow_mul, ← pow_succ']

/-- The powers leave the supremum of the slab and the seminorms only. -/
theorem doubled_le (hr : IsReflectionPositiveState ν.toMeasure) (hk : k ≤ b)
    (hW : Within n (2 * k - b) b W) (hM : ∀ σ, |W σ| ≤ M) (hZ : Above n b Z) :
    |doubled ν n k W Z| ≤ M * form ν n b Z Z := by
  obtain ⟨A, hA⟩ := (isCompact_range hZ.continuous.abs).bddAbove
  have hA' (σ) : |Z σ| ≤ A := hA ⟨σ, rfl⟩
  have hp (m : ℕ) := doubled_power hr hZ hA' m hk hW hM
  have hf := form_nonneg hr hZ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ν.toMeasure.nonempty_of_neZero.some)
  set t := |doubled ν n k W Z| with ht
  set y := form ν n b Z Z with hy
  by_contra! hlt
  have ht0 : 0 < t := (mul_nonneg hM0 hf).trans_lt hlt
  have hne : 0 < M * y := by
    refine (mul_nonneg hM0 hf).lt_of_ne fun h0 => ?_
    have h1 := hp 1
    rcases mul_eq_zero.mp h0.symm with h2 | h2
    · rw [h2, zero_pow (by norm_num), zero_mul, mul_zero] at h1
      exact absurd h1 (not_le.mpr (pow_pos ht0 _))
    · rw [h2, zero_pow (by norm_num), zero_mul] at h1
      exact absurd h1 (not_le.mpr (pow_pos ht0 _))
  have hy0 : 0 < y := hf.lt_of_ne fun h => by rw [← h, mul_zero] at hne; exact lt_irrefl _ hne
  have h1 : 1 < t / (M * y) := (one_lt_div hne).mpr hlt
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < 2))).eventually_gt_atTop (A ^ 2 / y) |>.exists
  refine absurd (hp m) (not_le.mpr ?_)
  simp only [Function.comp_apply, div_pow] at hm
  rw [div_lt_div_iff₀ hy0 (by positivity)] at hm
  have h4 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  refine lt_of_mul_lt_mul_right ?_ hy0.le
  calc _ = A ^ 2 * (M * y) ^ 2 ^ m := by
        rw [mul_pow, show y ^ 2 ^ m = y ^ (2 ^ m - 1) * y by rw [← pow_succ, Nat.sub_add_cancel h4]]
        ring
    _ < _ := hm

/-- A bounded factor in the slab between two mirrors. -/
theorem size_mul (hr : IsReflectionPositiveState ν.toMeasure) (hab : a ≤ b)
    (hW : Within n a b W) (hM : ∀ σ, |W σ| ≤ M) (hZ : Above n b Z) :
    size ν n a (W * Z) ≤ M * size ν n b Z := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ν.toMeasure.nonempty_of_neZero.some)
  refine size_le hr (above_mul hW.above (hZ.mono hab)) (mul_nonneg hM0 size_nonneg) ?_
  have h1 := doubled_le (W := W * reflect n a W) (M := M * M) hr hab
    ((hW.mono (by omega) le_rfl).mul ((hW.reflect a).mono le_rfl (by omega))) (fun σ => by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0) hZ
  rw [mul_pow, size_sq hr hZ, sq M]
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply, reflect]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
