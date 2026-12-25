module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Mark

/-! An insertion separated along a steep normal from all other bounded observables gains a
full power of the ratio of its movement to the gap for every cancelled moment,
positive/highpass.md and positive/branching.md (5). The same bound holds as an operator bound
and can be repeated for several insertions along one normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Finset
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {a b : ℤ}
  {F X Z : SpinConfiguration N → ℝ} {s l g : ℕ} {γ : Site → ℝ} {m M A B : ℝ}

/-- The insertion averaged over its shifts. -/
def moved (s : ℕ) (γ : Site → ℝ) (F : SpinConfiguration N → ℝ) : SpinConfiguration N → ℝ :=
  ∑ z ∈ Table.Smooth.box s, γ z • Ratio.Trace.Shift.shift z F

theorem continuous_moved (hF : Continuous F) : Continuous (moved s γ F) := by
  unfold moved
  exact Finset.sum_induction _ Continuous (fun _ _ => Continuous.add) continuous_const
    fun z _ => (hF.comp (continuous_pi fun x => continuous_apply (x + z))).const_smul (γ z)

theorem moved_apply (σ : SpinConfiguration N) :
    moved s γ F σ = ∑ z ∈ Table.Smooth.box s, γ z * Ratio.Trace.Shift.shift z F σ := by
  simp only [moved, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem moved_le (hγ : Cancels s l m γ) (hM : ∀ σ, |F σ| ≤ M) (σ : SpinConfiguration N) :
    |moved s γ F σ| ≤ m * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM σ)
  rw [moved_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun z _ => ?_).trans ((sum_mul _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right hγ.mass hM0))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

theorem integral_moved (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hX : Continuous X) (hZ : Continuous Z) :
    ∫ σ, reflect n a X σ * (moved s γ F σ * Z σ) ∂ν.toMeasure =
      ∑ z ∈ Table.Smooth.box s, γ z * bridge hr n a hF hX hZ (tau (turn n z)) (tau (-z)) := by
  have hc (z : Site) : Continuous fun σ => reflect n a X σ * (Ratio.Trace.Shift.shift z F σ * Z σ) :=
    (continuous_mirror hX n a).mul ((hF.comp (continuous_pi fun x => continuous_apply (x + z))).mul hZ)
  have h1 (σ : SpinConfiguration N) : reflect n a X σ * (moved s γ F σ * Z σ) =
      ∑ z ∈ Table.Smooth.box s, γ z * (reflect n a X σ * (Ratio.Trace.Shift.shift z F σ * Z σ)) := by
    rw [moved_apply, sum_mul, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun z _ =>
    ((hc z).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul (γ z)]
  exact sum_congr rfl fun z _ => by rw [integral_const_mul, bridge_shift hr hF hX hZ]

/-- The constant of the separated insertions. -/
def gain : ℝ := 2654208

/-- The gap in units of the movement. -/
theorem split_gap (hs : 0 < s) (hg : gain * s ≤ g) : ∃ T : ℕ, 0 < T ∧ 8 * s ≤ T ∧ 3456 * s ≤ T ∧
    6 * s + 6 * T ≤ g ∧ g ≤ 12 * T := by
  have h1 : 2654208 * s ≤ g := by unfold gain at hg; exact_mod_cast hg
  exact ⟨(g - 6 * s) / 6, by omega, by omega, by omega, by omega, by omega⟩

theorem rate_le {T : ℕ} (hT : 0 < T) (hg : g ≤ 12 * T) (hg' : 0 < g) (hl : 0 < l) :
    64 * (3456 * s / T : ℝ) ^ l ≤ (gain * s / g) ^ l := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hg₀ : (0:ℝ) < g := by exact_mod_cast hg'
  have h1 : (64:ℝ) ≤ 64 ^ l := le_self_pow₀ (by norm_num) hl.ne'
  calc _ ≤ 64 ^ l * (3456 * s / T : ℝ) ^ l := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (64 * (3456 * s / T)) ^ l := (mul_pow _ _ _).symm
    _ ≤ _ := by
      refine pow_le_pow_left₀ (by positivity) ?_ l
      rw [mul_div_assoc', div_le_div_iff₀ hT' hg₀]
      have h2 : (g:ℝ) ≤ 12 * T := by exact_mod_cast hg
      have h3 : (0:ℝ) ≤ s := Nat.cast_nonneg s
      unfold gain
      nlinarith

/-- Without movement the weights vanish. -/
theorem moved_zero (hγ : Cancels 0 l m γ) (hl : 0 < l) : moved 0 γ F = 0 := by
  have h1 : Table.Smooth.box 0 = {0} := by
    ext z
    simp only [Table.Smooth.box, Fintype.mem_piFinset, Nat.cast_zero, neg_zero, Icc_self,
      mem_singleton]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have h2 := hγ.moment 1 (by rwa [MvPolynomial.totalDegree_one])
  rw [h1, sum_singleton, map_one, mul_one] at h2
  rw [moved, h1, sum_singleton, h2, zero_smul]

theorem box_height (hn : Steep ν n) {z : Site} (hz : z ∈ Table.Smooth.box s) :
    |n.ht z| ≤ 6 * s := by
  have h1 : z = ∑ i : Fin 3, z i • (Pi.single i 1 : Site) := by
    funext j
    rw [Finset.sum_apply, sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have h2 (i : Fin 3) : |z i * n.ht (Pi.single i 1)| ≤ s * 2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hz i)))
      (step_height hn ⟨i, 1, .inl rfl, rfl⟩) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [h1, map_sum]
  simp only [map_zsmul, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => h2 i).trans_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem above_moved (hn : Steep ν n) (hF : Above n a F) : Above n (a - 6 * s) (moved s γ F) := by
  unfold moved
  refine Finset.sum_induction _ (Above n (a - 6 * s)) (fun _ _ => Above.add)
    ⟨continuous_const, ∅, fun _ _ _ => rfl, fun _ h => absurd h (notMem_empty _)⟩ fun z hz => ?_
  have := abs_le.mp (box_height hn hz)
  exact ((hF.shift z).mono (by omega)).smul (γ z)

/-- The operator bound of one insertion. It can be repeated along the same normal. -/
theorem moved_size (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) (hab : a ≤ b)
    (hF : Within n a b F) (hM : ∀ σ, |F σ| ≤ M) (hZ : Above n (b + g) Z) (hγ : Cancels s l m γ)
    (hl : 0 < l) (hg : gain * s ≤ g) (hg' : 0 < g) :
    size ν n (a - g) (moved s γ F * Z) ≤ m * (gain * s / g) ^ l * M * size ν n (b + g) Z := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ν.toMeasure.nonempty_of_neZero.some)
  have hm : 0 ≤ m := (sum_nonneg fun _ _ => abs_nonneg _).trans hγ.mass
  have hE : 0 ≤ m * (gain * s / g) ^ l * M := by unfold gain; positivity
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : size ν n (a - g) (moved 0 γ F * Z) = 0 := by
      rw [moved_zero hγ hl, zero_mul, size, form]
      simp
    rw [h0]
    exact mul_nonneg hE size_nonneg
  obtain ⟨T, hT₀, hT, hT', hTg, hgT⟩ := split_gap hs hg
  have hsg : 6 * s ≤ g := by omega
  set W := moved s γ F * Z with hW
  have hWa : Above n (a - g) W :=
    above_mul ((above_moved hn hF.above).mono (by omega)) (hZ.mono (by omega))
  let X := Ratio.Trace.Shift.shift ((g:ℤ) • n.v) W
  have hht : n.ht ((g:ℤ) • n.v) = 2 * g := by
    rw [map_zsmul, n.ht_v, smul_eq_mul, mul_comm]
  have hX : Above n (a + 6 * s + 6 * T) X := (hWa.shift _).mono (by rw [hht]; omega)
  have h1 : reflect n a X = reflect n (a - g) W := by
    funext σ
    simp only [X, reflect, shift_apply]
    congr 1
    funext x
    simp only [Function.comp_apply, Normal.mirror, map_add, map_zsmul, n.ht_v, smul_eq_mul]
    congr 1
    module
  have h2 : size ν n (a + 6 * s + 6 * T) X ≤ size ν n (a - g) W := by
    rw [size_shift hr hWa.continuous]
    exact size_mono hr hWa (by rw [hht]; omega)
  have h3 : size ν n (b + 6 * s + 6 * T) Z ≤ size ν n (b + g) Z := size_mono hr hZ (by omega)
  have h4 := bridge_bound hr hn hab hF hM hT hT' hT₀ hX (hZ.mono (by omega)) hγ
  rw [← integral_moved hr hF.continuous hX.continuous hZ.continuous, h1] at h4
  have h5 : ∫ σ, reflect n (a - g) W σ * (moved s γ F σ * Z σ) ∂ν.toMeasure =
      size ν n (a - g) W ^ 2 := by
    rw [size_sq hr hWa]
    exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  rw [h5] at h4
  have h6 := (le_abs_self _).trans h4
  rcases (size_nonneg (ν := ν) (n := n) (k := a - g) (F := W)).eq_or_lt with h7 | h7
  · rw [← h7]
    exact mul_nonneg hE size_nonneg
  refine le_of_mul_le_mul_right ?_ h7
  rw [← sq]
  refine h6.trans ?_
  have h8 := mul_le_mul_of_nonneg_left (rate_le (s := s) hT₀ hgT hg' hl) hm
  have h9 : M * (size ν n (a + 6 * s + 6 * T) X * size ν n (b + 6 * s + 6 * T) Z) ≤
      M * (size ν n (a - g) W * size ν n (b + g) Z) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 size_nonneg size_nonneg) hM0
  refine (mul_le_mul h8 h9 (mul_nonneg hM0 (mul_nonneg size_nonneg size_nonneg))
    (mul_nonneg hm (by unfold gain; positivity))).trans_eq ?_
  ring

/-- A continuous observable of finitely many sites below a level. -/
structure Below (n : Normal) (k : ℤ) (F : SpinConfiguration N → ℝ) : Prop where
  continuous : Continuous F
  support : ∃ S : Finset Site, DependsOn F S ∧ ∀ x ∈ S, n.ht x ≤ k

theorem Below.reflect {k : ℤ} (h : Below n k F) (j : ℤ) : Above n (2 * j - k) (reflect n j F) := by
  classical
  obtain ⟨S, hS, hk⟩ := h.support
  refine ⟨continuous_mirror h.continuous n j, _, depends_reflect hS n j, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have := hk y hy
  rw [n.ht_mirror]
  omega

/-- One insertion between two bounded observables of finitely many sites. -/
theorem separated_local (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) (hab : a ≤ b)
    (hF : Within n a b F) (hM : ∀ σ, |F σ| ≤ M) (hX : Below n (a - g) X) (hA : ∀ σ, |X σ| ≤ A)
    (hZ : Above n (b + g) Z) (hB : ∀ σ, |Z σ| ≤ B) (hγ : Cancels s l m γ) (hl : 0 < l) (hg : 0 < g) :
    |∫ σ, X σ * (moved s γ F σ * Z σ) ∂ν.toMeasure| ≤
      m * (gain * s / g) ^ l * (M * (A * B)) := by
  have hσ := ν.toMeasure.nonempty_of_neZero.some
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM hσ)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA hσ)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB hσ)
  have hm : 0 ≤ m := (sum_nonneg fun _ _ => abs_nonneg _).trans hγ.mass
  have hS : 0 ≤ m * (M * (A * B)) := by positivity
  by_cases hs : gain * s ≤ g
  · have hW := moved_size hr hn hab hF hM hZ hγ hl hs hg
    have h1 : Above n (a - g) (reflect n (a - g) X) := (hX.reflect (a - g)).mono (by omega)
    have hsg : 6 * s ≤ g := by
      have : 2654208 * s ≤ g := by unfold gain at hs; exact_mod_cast hs
      omega
    have h2 : Above n (a - g) (moved s γ F * Z) :=
      above_mul ((above_moved hn hF.above).mono (by omega)) (hZ.mono (by omega))
    have h3 := form_le hr h2 h1
    have h4 : form ν n (a - g) (moved s γ F * Z) (reflect n (a - g) X) =
        ∫ σ, X σ * (moved s γ F σ * Z σ) ∂ν.toMeasure :=
      integral_congr_ae (.of_forall fun σ => by
        simp only [reflect, comp_mirror, Pi.mul_apply]
        ring)
    rw [h4] at h3
    refine h3.trans ((mul_le_mul (hW.trans (mul_le_mul_of_nonneg_left (size_le_bound hr hZ hB)
      (by unfold gain; positivity))) (size_le_bound hr h1 fun σ => hA _) size_nonneg
        (by unfold gain; positivity)).trans_eq (by ring))
  · have h1 : 1 ≤ (gain * s / g : ℝ) ^ l := by
      refine one_le_pow₀ ((one_le_div (by exact_mod_cast hg)).mpr (not_le.mp hs).le)
    have h2 := norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
      (f := fun σ => X σ * (moved s γ F σ * Z σ)) (C := m * (M * (A * B))) (.of_forall fun σ => by
        rw [norm_mul, norm_mul]
        refine (mul_le_mul (hA σ) (mul_le_mul (moved_le hγ hM σ) (hB σ) (abs_nonneg _)
          (mul_nonneg hm hM0)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hA0).trans_eq (by ring))
    rw [probReal_univ, mul_one] at h2
    refine h2.trans ?_
    calc _ ≤ (gain * s / g : ℝ) ^ l * (m * (M * (A * B))) := le_mul_of_one_le_left hS h1
      _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
