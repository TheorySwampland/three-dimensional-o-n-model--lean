module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Stride
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Long steps are cheap in the mean, uniformly over all boxes and over all laws
whose cost is small against the volume of the box. A sequence of
counterexamples would have a translation-invariant Gibbs limit against the
sublinear growth of the free distance, continuity/stem.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

theorem exists_uniform_step (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsGibbsState β ν) (hp : ‖p‖ = 1)
    (k : Fin 3) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ π : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant π →
      IsGibbsState β π → mileage β π p k n ≤ ε * n) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ (c : Site) (K : ℝ)
      (P : ProbabilityMeasure (SpinConfiguration N)), 0 ≤ K → K ≤ κ * (2 * R + 1) ^ 3 →
        IsCheap ν K P → ∑ x ∈ move c (box R),
          ∫ σ, distance β (amplitude p σ) x (x + Pi.single k (n : ℤ)) ∂P.toMeasure ≤
            4 * ε * n * (move c (box R)).card := by
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  by_contra hcon
  push Not at hcon
  have hseq (j : ℕ) := hcon (1 / ((j:ℝ) + 1)) Nat.one_div_pos_of_nat j
  choose R hR c K P hK hK' hP hbig using hseq
  have hRt : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_id
  have hKt : Tendsto (fun j => K j / (2 * R j + 1 : ℝ) ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => div_nonneg (hK j) (by positivity)) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [div_le_iff₀ (by positivity)]
    exact hK' j
  obtain ⟨π, φ, hφ, hπ⟩ := CompactSpace.tendsto_subseq fun j => averaged (P j) (c j) (R j)
  have hRφ := hRt.comp hφ.tendsto_atTop
  have hKφ := hKt.comp hφ.tendsto_atTop
  have ht : IsTranslationInvariant π := stationary_of_averages (P := P ∘ φ) (c := c ∘ φ) hRφ hπ
  have hg : IsGibbsState β π := gibbs_of_averages (P := P ∘ φ) (c := c ∘ φ) (K := K ∘ φ) hν hKφ
    (fun j G hG h0 => (hP (φ j)).integral_le hG h0) hπ
  set δ := ε * n / (4 * (n + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨T, hT, hex⟩ := exists_cheap_excess (N := N) hN hβ.le hδ0
  set L := bondCost β * n + 2 * ((n + 1) * T) with hL
  have hL0 : 0 ≤ L := by
    have := bondCost_nonneg hβ
    positivity
  obtain ⟨Λ, hΛ⟩ := exists_clip hN hβ hg hp k n hL0 (show 0 < ε * n by positivity)
  have hcl : Continuous fun σ : SpinConfiguration N =>
      clipped β L Λ (amplitude p σ) 0 (Pi.single k (n : ℤ)) :=
    (continuous_clipped β L Λ 0 _).comp (Color.continuous_amplitude p)
  have h1 := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ)
    (BoundedContinuousFunction.mkOfCompact ⟨_, hcl⟩)).eventually_lt_const hΛ
  obtain ⟨j, hj1, hj2⟩ := (h1.and (hKφ.eventually_lt_const hδ0)).exists
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
    Function.comp_apply] at hj1 hj2
  have h2 := hex ν (P (φ j)) (K (φ j)) hν (hP _) p hp
  have h3 := sum_step_le hβ hν (hP (φ j)) hp hN (h2 ∅).1 (fun S => (h2 S).2) Λ k n
    (move (c (φ j)) (box (R (φ j))))
  rw [integral_averaged_continuous _ _ _ hcl] at hj1
  have hcard : (0:ℝ) < (move (c (φ j)) (box (R (φ j)))).card :=
    Nat.cast_pos.mpr (ball_nonempty _ _).card_pos
  rw [inv_mul_lt_iff₀ hcard] at hj1
  have h4 : K (φ j) ≤ δ * (move (c (φ j)) (box (R (φ j)))).card := by
    rw [ball_card]
    push_cast
    exact ((div_lt_iff₀ (by positivity)).mp hj2).le
  have h5 := hbig (φ j)
  have h6 := hs π ht hg
  set q : ℝ := ((move (c (φ j)) (box (R (φ j)))).card : ℝ)
  have h7 : 4 * (n + 1) * (K (φ j) + δ * q) ≤ 2 * ε * n * q := by
    have h8 : 4 * (n + 1) * (δ * q + δ * q) = 2 * ε * n * q := by
      rw [hδ]
      field_simp
      ring
    rw [← h8]
    exact mul_le_mul_of_nonneg_left (add_le_add_left h4 _) (by positivity)
  have h9 : q * (mileage β π p k n + ε * n) ≤ q * (2 * ε * n) :=
    mul_le_mul_of_nonneg_left (by linarith only [h6]) hcard.le
  linarith only [h3, h5, h7, h9, hj1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
