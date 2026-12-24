module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Smoothing

/-! In thin slabs the marked potential is close in mean square, also with random
weights, to a finite combination of its spatial averages with smooth
deterministic coefficients, continuity/scalar-variance/slice.md section 4.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Mark (Axes)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ → ℝ}

theorem memLp_sq {W : Ω → ℝ} (hW : MemLp W 4 μ) : MemLp (fun ω => W ω ^ 2) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω => W ω ^ 2) μ := hW.aestronglyMeasurable.pow 2
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  have := hW.integrable_norm_pow (by norm_num : (4:ℕ) ≠ 0)
  refine this.congr (.of_forall fun ω => ?_)
  change |W ω| ^ 4 = (W ω ^ 2) ^ 2
  rw [← sq_abs (W ω)]
  ring

theorem Moderate.memLp_sq {f : Ω → ℝ} (hf : Moderate μ m f) : MemLp (fun ω => f ω ^ 2) 2 μ := by
  simpa only [sq] using (hf.mul hf).memLp_two

theorem integrable_weight {W f : Ω → ℝ} (hW : MemLp W 4 μ) (hf : Moderate μ m f) :
    Integrable (fun ω => W ω ^ 2 * f ω ^ 2) μ := (Compact.memLp_sq hW).integrable_mul hf.memLp_sq

theorem integral_weight_le {W f : Ω → ℝ} (hW : MemLp W 4 μ) (hf : Moderate μ m f) {S : ℝ}
    (hS : ∫ ω, W ω ^ 4 ∂μ ≤ S) : ∫ ω, W ω ^ 2 * f ω ^ 2 ∂μ ≤ √S * √(m 4) := by
  have h := integral_mul_le (Compact.memLp_sq hW) hf.memLp_sq
  have e (t : ℝ) : (t ^ 2) ^ 2 = |t| ^ 4 := by
    rw [← sq_abs t]
    ring
  have e' (t : ℝ) : (t ^ 2) ^ 2 = t ^ 4 := by ring
  refine (integral_congr_ae (.of_forall fun ω => ?_)).trans_le (h.trans ?_)
  · exact (abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  · refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    · simpa only [e'] using hS
    · simpa only [e] using hf.le 4

theorem box_floor_le {t : ℝ} (ht : 1 ≤ t) : ((box ⌊t⌋₊).card : ℝ) ≤ 27 * t ^ 3 := by
  have h := Nat.floor_le (by linarith : 0 ≤ t)
  rw [Pressure.box_card]
  push_cast
  calc (2 * (⌊t⌋₊ : ℝ) + 1) ^ 3 ≤ (3 * t) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = _ := by ring

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {π : SpinConfiguration N → Site → Site} {D : LatticeBond → SpinConfiguration N → ℝ}

theorem finiteRank (hβ : 0 < β) (hm : Moments β E ν) (he : Energy β E ν) (ht : LowerTail β E ν)
    (hr : Represents β E ν π D) : FiniteRank β E ν := by
  intro L M S
  obtain ⟨m₂, b, B, G, hF⟩ := hr.frame hβ ht
  obtain ⟨m, C, hU⟩ := exists_rough hm he L
  obtain ⟨T, hT, hs⟩ := hF.exists_thin_weight m C (max S 0) (le_max_right _ _) (M := M + 1) (by omega)
  let A := √(max S 0) * √(m 4)
  refine ⟨54 * ((M + 1 : ℕ) : ℝ) ^ 2 * A + 864 * T, by positivity,
    fun ε κ hε hε1 hκ hκ1 n h ψ hP => ?_⟩
  obtain ⟨a0, a1, a8⟩ := root_bounds hκ hκ1
  let θ := κ ^ ((1:ℝ)/32)
  have hθ : 0 < θ := Real.rpow_pos_of_pos hκ _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one hκ.le hκ1 (by norm_num)
  have hw : ∀ᶠ R : ℕ in atTop, ∀ j, |average (M + 1) R (ψ j) (fun _ => 1) - 1| ≤ √θ := by
    refine eventually_all.mpr fun j => ?_
    have h1 := tendsto_average_one (hP.within_density j)
    rw [hP.mass j] at h1
    exact ((Metric.tendsto_nhds.mp h1) _ (Real.sqrt_pos.mpr hθ)).mono fun R hR => by
      rw [Real.dist_eq] at hR
      exact hR.le
  have hlarge {t : ℝ} (ht : 0 < t) : ∀ᶠ R : ℕ in atTop, 1 ≤ t * R :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht).eventually_ge_atTop 1
  filter_upwards [hs ε _ hε hε1 a0 a1, hw, hlarge hε, hlarge hκ, eventually_ge_atTop 1]
    with R hR hwR hεR hκR hR1 Q g hg d s K hK
  have hrough := hU R hR1 Q g hg
  rw [div_le_iff₀ (by positivity)]
  let U := bulk β E R Q g
  let X := slab (M * R) d s (ε * R)
  have hK' (x : Site) : MemLp (K x) 4 ν.toMeasure ∧ ∫ σ, K x σ ^ 4 ∂ν.toMeasure ≤ max S 0 :=
    ⟨(hK x).1, (hK x).2.trans (le_max_left _ _)⟩
  have hd (x k : Site) := (hrough.field (x + k)).sub (hrough.field x)
  have i₁ (x : Site) := integrable_weight (hK x).1 (hrough.field x)
  have i₂ (x k : Site) := integrable_weight (hK x).1 (hd x k)
  have key (x : Site) (hx : x ∈ X) : ∫ σ, K x σ ^ 2 * (U x σ -
      smoothed M R h ψ (fun y => U y σ) x) ^ 2 ∂ν.toMeasure ≤ 2 * θ * A +
        32 / (κ * R) ^ 3 * ∑ k ∈ box ⌊κ * R⌋₊,
          ∫ σ, K x σ ^ 2 * (U (x + k) σ - U x σ) ^ 2 ∂ν.toMeasure := by
    have h1 : 2 * θ * ∫ σ, K x σ ^ 2 * U x σ ^ 2 ∂ν.toMeasure ≤ 2 * θ * A :=
      mul_le_mul_of_nonneg_left (integral_weight_le (hK' x).1 (hrough.field x) (hK' x).2)
        (by positivity)
    refine le_trans ?_ (add_le_add h1 le_rfl)
    rw [← integral_finsetSum _ fun k _ => i₂ x k, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((i₁ x).const_mul _) ((integrable_finsetSum _ fun k _ => i₂ x k).const_mul _)]
    refine integral_mono_of_nonneg (.of_forall fun σ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (((i₁ x).const_mul _).add ((integrable_finsetSum _ fun k _ => i₂ x k).const_mul _))
      (.of_forall fun σ => ?_)
    have h2 := mul_le_mul_of_nonneg_left (smoothed_sq_le hκ hR1 hP (Real.sqrt_le_one.mpr hθ1) hwR
      (fun y => U y σ) (slab_subset _ _ _ _ hx)) (sq_nonneg (K x σ))
    rw [Real.sq_sqrt hθ.le] at h2
    refine h2.trans (le_of_eq ?_)
    change _ = 2 * θ * (K x σ ^ 2 * U x σ ^ 2) + 32 / (κ * R) ^ 3 *
      ∑ k ∈ box ⌊κ * R⌋₊, K x σ ^ 2 * (U (x + k) σ - U x σ) ^ 2
    rw [← Finset.mul_sum]
    ring
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
  have hcard : (X.card : ℝ) ≤ 27 * ((M + 1 : ℕ) : ℝ) ^ 2 * ε * R ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_le_card (slab_mono M R d s _))).trans
      (slab_card_le (by omega) d s hεR)
  have h3 : ∑ k ∈ box ⌊κ * R⌋₊, ∑ x ∈ X,
      ∫ σ, K x σ ^ 2 * (U (x + k) σ - U x σ) ^ 2 ∂ν.toMeasure ≤
        27 * (κ * R) ^ 3 * (T * ε * θ * R ^ 3) := by
    refine (Finset.sum_le_card_nsmul _ _ (T * ε * θ * R ^ 3) fun k hk => ?_).trans ?_
    · refine (Finset.sum_le_sum_of_subset_of_nonneg (slab_mono M R d s _) fun x _ _ =>
        integral_nonneg fun σ => mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans ?_
      refine (hR U hrough K hK' k (fun i => ?_) d s).trans_eq (by rw [sqrt_sqrt_root hκ])
      rw [a8]
      have h4 := abs_le.mpr ((Pressure.box_mem_iff _ _).mp hk i)
      have h5 := Nat.floor_le (by positivity : 0 ≤ κ * R)
      calc |(k i : ℝ)| ≤ (⌊κ * R⌋₊ : ℝ) := by exact_mod_cast h4
        _ ≤ _ := h5
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_floor_le hκR) (by positivity)
  calc (X.card : ℝ) * (2 * θ * A) + 32 / (κ * R) ^ 3 * ∑ k ∈ box ⌊κ * R⌋₊, ∑ x ∈ X,
        ∫ σ, K x σ ^ 2 * (U (x + k) σ - U x σ) ^ 2 ∂ν.toMeasure ≤
      27 * ((M + 1 : ℕ) : ℝ) ^ 2 * ε * R ^ 3 * (2 * θ * A) +
        32 / (κ * R) ^ 3 * (27 * (κ * R) ^ 3 * (T * ε * θ * R ^ 3)) := by gcongr
    _ = _ := by
      field_simp
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
