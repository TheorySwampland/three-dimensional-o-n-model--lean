module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Approximation

/-!
# One compact range of lattice dilations

A growing stencil need not be chosen at a prescribed ratio to the
observation radius. On every interval bounded away from both the
observation radius and physical width zero, the row limit is uniform.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

variable {a b d : ℝ}

/-- The split and its target at all arities in a compact band. -/
def Accurate (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (c : Part)
    (J : ℕ) (d t : ℝ) : Prop :=
  ∀ m ≤ J, ∀ y ∈ band m J, (∀ j s, Function.Injective (shifted t y j s)) ∧
    ∀ l : Fin m → Fin 2,
      |splitStress G Δ B (Real.sqrt 2 * t) (polarization c) 0 (.inl ∘ l) y -
        target G c l y| < d

theorem accurate_small (hg : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (c : Part) (J : ℕ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Accurate G Δ B c J d t := by
  refine (eventually_all_finite (Set.finite_Iic J)).mpr fun m _ => ?_
  filter_upwards [shifted_distinct m J,
    eventually_all.mpr (fun l : Fin m → Fin 2 => split_uniform hg hs c l J hd)] with t hi ht
  exact fun y hy => ⟨fun j s => hi j s y hy, fun l => ht l y hy⟩

theorem Single.accurate_small (hT : Single K Δ B G)
    (c : Part) (J : ℕ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Accurate G Δ B c J d t := by
  refine (eventually_all_finite (Set.finite_Iic J)).mpr fun m _ => ?_
  filter_upwards [shifted_distinct m J,
    eventually_all.mpr (fun l : Fin m → Fin 2 => hT.uniform c l J hd)] with t hi ht
  exact fun y hy => ⟨fun j s => hi j s y hy, fun l => ht l y hy⟩

theorem Accurate.approximates_of_single {J : ℕ} {t : ℝ} {R : ℕ → ℕ+}
    (hgood : Accurate G Δ B c J d t)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G)
    (hn : Tendsto n atTop atTop) (hr : Tendsto R atTop atTop)
    (hp : 0 < t) (ht : Tendsto (fun j => (spread (mesh (n j)) (R j)).val) atTop (𝓝 t)) :
    ∀ᶠ j in atTop, Approximates ν z G c 1 J (n j) (trial Δ B z c (mesh (n j)) (R j)) d := by
  simp only [Approximates, one_mul]
  refine (eventually_all_finite (Set.finite_Iic J)).mpr fun m hm =>
    eventually_all.mpr fun l => ?_
  refine compact_approximation (n := n)
    (fun y hy => hT.continuous c l (band_distinct hy))
    (fun y hy => (hgood m hm y hy).2 l) ?_
  exact fun φ hφ y hy x hx => trial_limit_of_magnetic hν hS h hT.magnetization (mesh_vanishing.comp (hn.comp hφ))
    (hr.comp hφ) hp (ht.comp hφ) c l (hgood m hm y hy).1 hx

theorem Accurate.approximates {J : ℕ} {t : ℝ} {R : ℕ → ℕ+}
    (hgood : Accurate G Δ B c J d t)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T)
    (hn : Tendsto n atTop atTop) (hr : Tendsto R atTop atTop)
    (hp : 0 < t) (ht : Tendsto (fun j => (spread (mesh (n j)) (R j)).val) atTop (𝓝 t)) :
    ∀ᶠ j in atTop, Approximates ν z G c 1 J (n j) (trial Δ B z c (mesh (n j)) (R j)) d :=
  hgood.approximates_of_single hν hS h (Single.of_tensor h hT) hn hr hp ht

theorem trial_approximates_of_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G)
    (c : Part) (J : ℕ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      Approximates ν z G c 1 J n (trial Δ B z c (mesh n) (steps t n)) d := by
  filter_upwards [Single.accurate_small hT c J hd,
    self_mem_nhdsWithin] with t ht ht'
  exact ht.approximates_of_single hν hS h hT tendsto_id (steps_grow ht') ht' (tendsto_spread ht')

theorem trial_approximates (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T)
    (c : Part) (J : ℕ) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      Approximates ν z G c 1 J n (trial Δ B z c (mesh n) (steps t n)) d :=
  trial_approximates_of_single hν hS h (Single.of_tensor h hT) c J hd

theorem compact_window_of_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G) (c : Part) (J : ℕ)
    (ha : 0 < a) (hb : ∀ t ∈ Set.Ioc 0 b, Accurate G Δ B c J d t) :
    ∀ᶠ R : ℕ+ in atTop, ∀ n : ℕ, R.val ≤ n → (spread (mesh n) R).val ∈ Set.Icc a b →
      Approximates ν z G c 1 J n (trial Δ B z c (mesh n) R) d := by
  by_contra! hf
  have he (i : ℕ) : ∃ R : ℕ+, i ≤ R.val ∧ ∃ n : ℕ, R.val ≤ n ∧
      (spread (mesh n) R).val ∈ Set.Icc a b ∧
      ¬ Approximates ν z G c 1 J n (trial Δ B z c (mesh n) R) d := by
    obtain ⟨R, hR, hr⟩ := (hf.and_eventually
      (tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop i))).exists
    exact ⟨R, hr, hR⟩
  choose R hR n hn hn' hbad using he
  have hr : Tendsto R atTop atTop := tendsto_atTop.mpr fun r =>
    (eventually_ge_atTop r.val).mono fun i hi => hi.trans (hR i)
  have hg : Tendsto n atTop atTop := tendsto_atTop_mono hn (tendsto_PNat_val_atTop_atTop.comp hr)
  obtain ⟨t, ht, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq hn'
  have hp : 0 < t := ha.trans_le ht.1
  obtain ⟨j, hj⟩ := ((hb _ ⟨hp, ht.2⟩).approximates_of_single hν hS h hT (hg.comp hφ.tendsto_atTop)
    (hr.comp hφ.tendsto_atTop) hp hl).exists
  exact hbad (φ j) hj

theorem compact_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T) (c : Part) (J : ℕ)
    (ha : 0 < a) (hb : ∀ t ∈ Set.Ioc 0 b, Accurate G Δ B c J d t) :
    ∀ᶠ R : ℕ+ in atTop, ∀ n : ℕ, R.val ≤ n → (spread (mesh n) R).val ∈ Set.Icc a b →
      Approximates ν z G c 1 J n (trial Δ B z c (mesh n) R) d :=
  compact_window_of_single hν hS h (Single.of_tensor h hT) c J ha hb

/-- The lower cutoff is independent of the upper cutoff. Only the
eventual lattice width is allowed to depend on both. -/
theorem trial_window_of_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G) (c : Part) (J : ℕ) (hd : 0 < d) :
    ∃ L : ℕ, 0 < L ∧ ∀ H : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ n : ℕ,
      L * (16 * R.val) ≤ n → n ≤ H * (16 * R.val) →
      Approximates ν z G c 1 J n (trial Δ B z c (mesh n) R) d := by
  obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Single.accurate_small hT c J hd)
  have hb' : 0 < b := hb
  obtain ⟨L, hL⟩ := exists_nat_gt b⁻¹
  have hL' := (inv_pos.mpr hb').trans hL
  have hp := Nat.cast_pos.mp hL'
  refine ⟨L, hp, fun H => ?_⟩
  have hpos : 0 < (((H : ℝ) + 1) * 16)⁻¹ := by positivity
  filter_upwards [compact_window_of_single hν hS h hT c J hpos hs] with R hR n hn hn'
  have hlo : L * R.val ≤ n := (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_left R.val
    (by decide : 0 < 16))).trans hn
  have hr := (Nat.le_mul_of_pos_left R.val hp).trans hlo
  have hnp : 0 < n := R.pos.trans_le hr
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
  apply hR n hr
  dsimp only [spread]
  rw [mesh_val hnp, ← div_eq_inv_mul]
  constructor
  · rw [le_div_iff₀ hnpos, inv_mul_le_iff₀ (by positivity), mul_assoc]
    have hw : n ≤ (H + 1) * (16 * R.val) := hn'.trans (Nat.mul_le_mul_right _ (Nat.le_succ H))
    exact_mod_cast hw
  · rw [div_le_iff₀ hnpos, ← inv_mul_le_iff₀ hb']
    exact (mul_le_mul_of_nonneg_right hL.le (Nat.cast_nonneg _)).trans (by exact_mod_cast hlo)

theorem trial_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T) (c : Part) (J : ℕ) (hd : 0 < d) :
    ∃ L : ℕ, 0 < L ∧ ∀ H : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ n : ℕ,
      L * (16 * R.val) ≤ n → n ≤ H * (16 * R.val) →
      Approximates ν z G c 1 J n (trial Δ B z c (mesh n) R) d :=
  trial_window_of_single hν hS h (Single.of_tensor h hT) c J hd


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
