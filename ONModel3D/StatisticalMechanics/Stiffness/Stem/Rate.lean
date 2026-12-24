module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase
import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The law of large numbers for the free distance in a phase. Averages along
an axis of a square integrable reading converge to its mean, since the phase
is mixing. If the mean free distance grew linearly, the free distance along
large multiples of some length would be at least half of its mean outside an
event of small probability, continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory ProbabilityTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

theorem integral_shift (ht : IsTranslationInvariant ν) (a : Site) {F : SpinConfiguration N → ℝ}
    (hF : Measurable F) : ∫ σ, F (shift a σ) ∂ν.toMeasure = ∫ σ, F σ ∂ν.toMeasure := by
  have h := integral_map (μ := ν.toMeasure) (continuous_shift a).measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [show ν.toMeasure.map (shift a) = ν.toMeasure from (ht a).map_eq] at h
  exact h.symm

theorem shift_shift (a b : Site) (σ : SpinConfiguration N) : shift b (shift a σ) = shift (a + b) σ :=
  funext fun x => congrArg σ (add_assoc a b x).symm

theorem distance_shift (β : ℝ) (p : SpinSpace N) (z x y : Site) (σ : SpinConfiguration N) :
    distance β (amplitude p (shift z σ)) x y = distance β (amplitude p σ) (z + x) (z + y) :=
  congrArg (fun t => -Real.log t) (free_shift β (amplitude p σ) z x y)

/-- The variance of averages along a line vanishes in a mixing state. -/
theorem tendsto_variance_line (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hp : IsPureGibbsState β ν) {X : SpinConfiguration N → ℝ} (hX : Measurable X)
    (hX2 : MemLp X 2 ν.toMeasure) {v : Site} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ => Var[fun σ => ∑ j ∈ Finset.range n, X (shift (j • v) σ); ν.toMeasure] /
      (n:ℝ) ^ 2) atTop (𝓝 0) := by
  let c (m : ℕ) := cov[X, X ∘ shift (m • v); ν.toMeasure]
  have hinj : Function.Injective fun m : ℕ => m • v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro m n h
    have h1 := congrFun h i
    simp only [Pi.smul_apply, nsmul_eq_mul] at h1
    exact_mod_cast mul_right_cancel₀ hi h1
  have hc : Tendsto (fun m => |c m|) atTop (𝓝 0) := by
    have h1 := (tendsto_covariance_of_pure ht hp hg hX2 hX2).comp hinj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h1
    have h2 := h1.abs
    rw [abs_zero] at h2
    exact h2
  have hm (j : ℕ) : MemLp (fun σ => X (shift (j • v) σ)) 2 ν.toMeasure :=
    hX2.comp_measurePreserving (ht _)
  have hij (i j : ℕ) (h : i ≤ j) : cov[fun σ => X (shift (i • v) σ),
      fun σ => X (shift (j • v) σ); ν.toMeasure] = c (j - i) := by
    have hY : Measurable (X ∘ shift ((j - i) • v)) := hX.comp (continuous_shift _).measurable
    have h1 := covariance_map (μ := ν.toMeasure) (Z := shift (i • v)) hX.aestronglyMeasurable
      hY.aestronglyMeasurable (continuous_shift _).measurable.aemeasurable
    rw [show ν.toMeasure.map (shift (i • v)) = ν.toMeasure from (ht _).map_eq] at h1
    refine Eq.trans ?_ h1.symm
    congr 1
    funext σ
    change _ = X (shift _ (shift _ σ))
    rw [shift_shift, ← add_nsmul, Nat.add_sub_cancel' h]
  have hle (n : ℕ) : Var[fun σ => ∑ j ∈ Finset.range n, X (shift (j • v) σ); ν.toMeasure] ≤
      2 * n * ∑ m ∈ Finset.range n, |c m| := by
    rw [variance_fun_sum' fun j _ => hm j]
    have h1 (i : ℕ) (hi : i ∈ Finset.range n) : ∑ j ∈ Finset.range n,
        cov[fun σ => X (shift (i • v) σ), fun σ => X (shift (j • v) σ); ν.toMeasure] ≤
          2 * ∑ m ∈ Finset.range n, |c m| := by
      have hin := Finset.mem_range.mp hi
      have h2 (j : ℕ) (_ : j ∈ Finset.range n) : cov[fun σ => X (shift (i • v) σ),
          fun σ => X (shift (j • v) σ); ν.toMeasure] ≤
            (if i ≤ j then |c (j - i)| else 0) + if j ≤ i then |c (i - j)| else 0 := by
        rcases le_total i j with h | h
        · rw [hij i j h, ite_eq_left h]
          exact (le_abs_self _).trans (le_add_of_nonneg_right (by split <;> positivity))
        · rw [covariance_comm, hij j i h, ite_eq_left h]
          exact (le_abs_self _).trans (le_add_of_nonneg_left (by split <;> positivity))
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib, two_mul, ← Finset.sum_filter, ← Finset.sum_filter]
      refine add_le_add ?_ ?_
      · rw [← Finset.sum_image (s := (Finset.range n).filter (i ≤ ·)) (g := fun j => j - i)
          (f := fun m => |c m|) fun a ha b hb h => by
            have h3 : i ≤ a := (Finset.mem_filter.mp ha).2
            have h4 : i ≤ b := (Finset.mem_filter.mp hb).2
            have h5 : a - i = b - i := h
            omega]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
        have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        exact Finset.mem_range.mpr (by omega)
      · rw [← Finset.sum_image (s := (Finset.range n).filter (· ≤ i)) (g := fun j => i - j)
          (f := fun m => |c m|) fun a ha b hb h => by
            have h3 : a ≤ i := (Finset.mem_filter.mp ha).2
            have h4 : b ≤ i := (Finset.mem_filter.mp hb).2
            have h5 : i - a = i - b := h
            omega]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (by omega)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
    ring
  have hlim := (hc.cesaro).const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  refine (hle n).trans_eq ?_
  field_simp

/-- The mean free distance along an axis. -/
def mileage (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : SpinSpace N) (k : Fin 3)
    (n : ℕ) : ℝ := ∫ σ, distance β (amplitude p σ) 0 (Pi.single k (n : ℤ)) ∂ν.toMeasure

theorem memLp_distance (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsGibbsState β ν) (hp : ‖p‖ = 1)
    (x : Site) (k : Fin 3) (n : ℕ) :
    MemLp (fun σ => distance β (amplitude p σ) x (x + Pi.single k (n : ℤ))) 2 ν.toMeasure := by
  obtain ⟨D, -, h⟩ := exists_distance_sq hN hβ
  exact (h ν hν p hp x k n).1

theorem memLp_axis (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsGibbsState β ν) (hp : ‖p‖ = 1)
    (k : Fin 3) (n : ℕ) :
    MemLp (fun σ => distance β (amplitude p σ) 0 (Pi.single k (n : ℤ))) 2 ν.toMeasure := by
  simpa using memLp_distance hN hβ hν hp 0 k n

theorem integral_distance_eq (ht : IsTranslationInvariant ν) (x : Site) (k : Fin 3) (n : ℕ) :
    ∫ σ, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ∂ν.toMeasure =
      mileage β ν p k n := by
  have h := integral_shift ht x (measurable_distance (N := N) β p 0 (Pi.single k (n : ℤ)))
  simpa only [distance_shift, add_zero, mileage] using h

theorem mileage_nonneg (hβ : 0 ≤ β) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : SpinSpace N) (k : Fin 3) (n : ℕ) : 0 ≤ mileage β ν p k n :=
  integral_nonneg fun σ => distance_nonneg hβ (Color.amplitude_nonneg p σ) _ _

theorem subadditive_mileage (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsGibbsState β ν)
    (ht : IsTranslationInvariant ν) (hp : ‖p‖ = 1) (k : Fin 3) :
    Subadditive (mileage β ν p k) := by
  intro m n
  have he : Pi.single k ((m + n : ℕ) : ℤ) = (Pi.single k (m : ℤ) + Pi.single k (n : ℤ) : Site) := by
    rw [← Pi.single_add]
    push_cast
    rfl
  have h1 := (memLp_axis hN hβ hν hp k m).integrable one_le_two
  have h2 := (memLp_distance hN hβ hν hp (Pi.single k (m : ℤ)) k n).integrable one_le_two
  rw [← integral_distance_eq ht (Pi.single k (m : ℤ)) k n, mileage, mileage, ← integral_add h1 h2]
  refine integral_mono_ae ((memLp_axis hN hβ hν hp k (m + n)).integrable one_le_two) (h1.add h2) ?_
  filter_upwards [ae_inner hβ.le hν hp] with σ hσ
  rw [he]
  exact distance_triangle hβ hσ _ _ _

/-- The free distance to a multiple of a length is at most a sum along the line. -/
theorem distance_multiple (hβ : 0 < β) {σ : SpinConfiguration N} (hσ : IsInner (amplitude p σ))
    (k : Fin 3) (m n : ℕ) : distance β (amplitude p σ) 0 (Pi.single k ((n * m : ℕ) : ℤ)) ≤
      ∑ j ∈ Finset.range n, distance β
        (amplitude p (shift (j • (Pi.single k (m : ℤ) : Site)) σ)) 0 (Pi.single k (m : ℤ)) := by
  induction n with
  | zero => simp [distance_self]
  | succ n ih =>
    have he : (Pi.single k (((n + 1) * m : ℕ) : ℤ) : Site) =
        n • (Pi.single k (m : ℤ) : Site) + Pi.single k (m : ℤ) := by
      rw [← Pi.single_smul, ← Pi.single_add]
      congr 1
      push_cast
      ring
    have he' : (Pi.single k ((n * m : ℕ) : ℤ) : Site) = n • (Pi.single k (m : ℤ) : Site) := by
      rw [← Pi.single_smul]
      congr 1
    rw [Finset.sum_range_succ, distance_shift, add_zero, he]
    rw [he'] at ih
    exact (distance_triangle hβ hσ _ _ _).trans (add_le_add ih le_rfl)

/-- If the mean free distance grows at the rate l, then along the multiples of
some length it is rarely below half of this growth. -/
theorem exists_long (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) (hp : ‖p‖ = 1) (k : Fin 3)
    {l : ℝ} (hl : 0 < l) (h1 : ∀ n : ℕ, l * n ≤ mileage β ν p k n)
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧ mileage β ν p k m ≤ (l + ε) * m) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ᶠ n : ℕ in atTop, ν.toMeasure.real {σ |
      distance β (amplitude p σ) 0 (Pi.single k ((n * m : ℕ) : ℤ)) ≤ l * (n * m) / 2} ≤ η := by
  obtain ⟨m, hm, hmle⟩ := h2 (η * l / 8) (by positivity)
  refine ⟨m, hm, ?_⟩
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hg := hν.gibbs
  have ht := hν.stationary
  have hpure := (maximal_phase hβ ht hg hν.length).1
  let v : Site := Pi.single k (m : ℤ)
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h k
    simp [v] at this
    omega
  let X (σ : SpinConfiguration N) := distance β (amplitude p σ) 0 v
  have hX : Measurable X := measurable_distance β p 0 v
  have hX2 : MemLp X 2 ν.toMeasure := memLp_axis hN hβ hg hp k m
  let T (n : ℕ) (σ : SpinConfiguration N) := ∑ j ∈ Finset.range n, X (shift (j • v) σ)
  have hT2 (n : ℕ) : MemLp (T n) 2 ν.toMeasure :=
    memLp_finsetSum _ fun j _ => hX2.comp_measurePreserving (ht _)
  have hTm (n : ℕ) : ∫ σ, T n σ ∂ν.toMeasure = n * mileage β ν p k m := by
    have hi (j : ℕ) : Integrable (fun σ => X (shift (j • v) σ)) ν.toMeasure :=
      (hX2.comp_measurePreserving (ht _)).integrable one_le_two
    refine (integral_finsetSum _ fun j _ => hi j).trans ?_
    refine (Finset.sum_congr rfl fun j _ => integral_shift ht (j • v) hX).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rfl
  have hvar := tendsto_variance_line ht hg hpure hX hX2 hv
  have hlim := hvar.div_const ((l * m / 4) ^ 2)
  rw [zero_div] at hlim
  filter_upwards [hlim.eventually_le_const (half_pos hη), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn0
  let c := l * (n * m) / 4
  have hc : 0 < c := by positivity
  let D (σ : SpinConfiguration N) := distance β (amplitude p σ) 0 (Pi.single k ((n * m : ℕ) : ℤ))
  have hD2 : MemLp D 2 ν.toMeasure := memLp_axis hN hβ hg hp k (n * m)
  have hDT : ∀ᵐ σ ∂ν.toMeasure, 0 ≤ T n σ - D σ := by
    filter_upwards [ae_inner hβ.le hg hp] with σ hσ
    exact sub_nonneg.mpr (distance_multiple hβ hσ k m n)
  have hsub : {σ | D σ ≤ l * (n * m) / 2} ⊆
      {σ | c ≤ |T n σ - ∫ σ, T n σ ∂ν.toMeasure|} ∪ {σ | c ≤ T n σ - D σ} := by
    intro σ hσ
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hσ
    have h3 := (abs_lt.mp hcon.1).1
    have h4 := mul_le_mul_of_nonneg_left (h1 m) hn'.le
    rw [hTm] at h3
    simp only [c] at h3 hcon
    linarith only [h3, h4, hσ, hcon.2]
  have h3 : ν.toMeasure.real {σ | c ≤ |T n σ - ∫ σ, T n σ ∂ν.toMeasure|} ≤ η / 2 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq (hT2 n) hc)).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
    refine le_trans (le_of_eq ?_) hn
    simp only [c]
    field_simp
    rfl
  have h4 : ν.toMeasure.real {σ | c ≤ T n σ - D σ} ≤ η / 2 := by
    have hi : Integrable (fun σ => T n σ - D σ) ν.toMeasure :=
      ((hT2 n).sub hD2).integrable one_le_two
    have h5 := mul_meas_ge_le_integral_of_nonneg hDT hi c
    have h6 : ∫ σ, (T n σ - D σ) ∂ν.toMeasure = n * mileage β ν p k m - mileage β ν p k (n * m) := by
      rw [integral_sub ((hT2 n).integrable one_le_two) (hD2.integrable one_le_two), hTm]
      rfl
    have h7 := h1 (n * m)
    have h8 := mul_le_mul_of_nonneg_left hmle hn'.le
    rw [h6] at h5
    push_cast at h7
    refine le_of_mul_le_mul_left (h5.trans ?_) hc
    simp only [c]
    linarith only [h7, h8]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (by linarith only [h3, h4]))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
