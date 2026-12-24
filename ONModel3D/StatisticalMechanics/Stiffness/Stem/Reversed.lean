module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Loose
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Free
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate
import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! In a translation-invariant Gibbs state the two-point function of an axis is
at most the mean of the free two-point function with the amplitudes. The free
resampling in growing boxes has Gibbs limits, all translation-invariant Gibbs
states have the same scalar products, and the resampling keeps the part of the
scalar product orthogonal to the axis. This replaces the uniqueness of the
signs at zero mean in continuity/stem.md section 1, for every direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement
open Color (amplitude)
open Sign (height upper foot)
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {u : Spin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- All translation-invariant Gibbs states have the same scalar products. -/
theorem integral_inner_eq (hN : 2 ≤ N.val) (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (ht' : IsTranslationInvariant ν) (hg' : IsGibbsState β ν)
    (x y : Site) : ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂μ.toMeasure =
      ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂ν.toMeasure := by
  let F : C(SpinConfiguration N, ℝ) := ⟨fun σ => ⟪(σ x).val, (σ y).val⟫_ℝ, continuous_spin_inner N x y⟩
  obtain ⟨ρ, hρ, -⟩ := exists_ergodic_maximizer N β
  have h (μ' : ProbabilityMeasure (SpinConfiguration N)) (hμ' : IsErgodicGibbsState β μ') :
      readings μ' F = readings ρ F := by
    obtain ⟨U, rfl⟩ := (uniqueIsotropic_of_two_le hN hβ).orbit hμ' hρ
    rw [readings, rotateLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (rotateConfig U).measurable.aemeasurable F.continuous.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun σ => U.inner_map_map _ _)
  exact (readings_eq_of_ergodic ht hg F h).trans (readings_eq_of_ergodic ht' hg' F h).symm

theorem continuous_height_pair (u : Spin N) (x y : Site) :
    Continuous fun σ : SpinConfiguration N => height u (σ x) * height u (σ y) :=
  (continuous_const.inner (continuous_spin N x)).mul (continuous_const.inner (continuous_spin N y))

theorem amplitude_shift (p : SpinSpace N) (z : Site) (σ : SpinConfiguration N) :
    amplitude p (shift z σ) = fun x => amplitude p σ (z + x) := rfl

theorem measurable_free_pair (β : ℝ) (p : SpinSpace N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N =>
      amplitude p σ x * amplitude p σ y * free β (amplitude p σ) x y := by
  have hc := Color.continuous_amplitude (N := N) p
  exact ((((continuous_apply x).comp hc).measurable).mul ((continuous_apply y).comp hc).measurable).mul
    ((measurable_free β x y).comp hc.measurable)

theorem free_pair_mem (hβ : 0 ≤ β) (u : Spin N) (σ : SpinConfiguration N) (x y : Site) :
    amplitude u.val σ x * amplitude u.val σ y * free β (amplitude u.val σ) x y ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := Color.amplitude_mem u σ x
  have h2 := Color.amplitude_mem u σ y
  have h3 := free_nonneg hβ (Color.amplitude_nonneg u.val σ) x y
  exact ⟨mul_nonneg (mul_nonneg h1.1 h2.1) h3, (mul_le_of_le_one_right (mul_nonneg h1.1 h2.1)
    (free_le_one _ _ _ _)).trans ((mul_le_of_le_one_right h1.1 h2.2).trans h1.2)⟩

/-- The two-point function of an axis against the free two-point function. -/
theorem integral_pair_le_free (hN : 2 ≤ N.val) (hβ : 0 < β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (u : Spin N) (x y : Site) :
    ∫ σ, ⟪u.val, (σ x).val⟫_ℝ * ⟪u.val, (σ y).val⟫_ℝ ∂ν.toMeasure ≤
      ∫ σ, amplitude u.val σ x * amplitude u.val σ y * free β (amplitude u.val σ) x y
        ∂ν.toMeasure := by
  obtain ⟨m, hm⟩ := (eventually_subset_box {x, y}).exists
  have hx : x ∈ box m := hm (by simp)
  have hy : y ∈ box m := hm (by simp)
  let Λ (j : ℕ) := box (j + m + 1)
  let P (j : ℕ) := loosened u β (Λ j) ν
  let κ (j : ℕ) : ℝ := 2 * β * (Frozen.crossing (Λ j)).card
  let V (σ : SpinConfiguration N) :=
    amplitude u.val σ x * amplitude u.val σ y * free β (amplitude u.val σ) x y
  let A (σ : SpinConfiguration N) : ℝ := ⟪foot u (σ x), foot u (σ y)⟫_ℝ
  have hfoot : Continuous (foot (N := N) u) := by
    have h : Continuous fun s : Spin N => height u s := continuous_const.inner continuous_subtypeVal
    exact continuous_subtypeVal.sub (h.smul continuous_const)
  have hA : Continuous A := (hfoot.comp (continuous_apply x)).inner (hfoot.comp (continuous_apply y))
  have hint {G : SpinConfiguration N → ℝ} (hG : Continuous G) (ρ : ProbabilityMeasure
      (SpinConfiguration N)) : Integrable G ρ.toMeasure :=
    hG.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsplit (σ : SpinConfiguration N) : ⟪(σ x).val, (σ y).val⟫_ℝ =
      A σ + height u (σ x) * height u (σ y) := Sign.inner_split u _ _
  have hP (j : ℕ) (G : SpinConfiguration N → ℝ) (hG : Continuous G) (h0 : ∀ σ, 0 ≤ G σ) :
      ∫ σ, G σ ∂(P j).toMeasure ≤ Real.exp (κ j) * ∫ σ, G σ ∂ν.toMeasure := by
    rw [integral_loosened u β (Λ j) ν hG, ← integral_update hg u (Λ j) hG, ← integral_const_mul]
    exact integral_mono (hint (continuous_loose u β _ hG) ν)
      ((hint (continuous_update u β _ hG) ν).const_mul _) fun σ => loose_le hβ.le u (Λ j) σ h0
  have hκ : Tendsto (fun j => κ j / (2 * (j:ℕ) + 1 : ℝ) ^ 3) atTop (𝓝 0) := by
    have h1 := (tendsto_boundary (R := fun j => j) tendsto_id (m + 1)).const_mul (12 * β)
    rw [mul_zero] at h1
    refine squeeze_zero (fun j => div_nonneg (by positivity) (by positivity)) (fun j => ?_) h1
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 : ((Frozen.crossing (Λ j)).card : ℝ) ≤ 6 * ((box (j + m + 1)).card - (box j).card) := by
      have h3 : ((Frozen.crossing (Λ j)).card : ℝ) ≤
          6 * ((box (j + m + 1) \ box (j + m)).card : ℝ) := by
        exact_mod_cast Frozen.crossing_box (j + m)
      have h4 : box j ⊆ box (j + m + 1) := by
        have := ball_mono 0 (show j ≤ j + m + 1 by omega)
        simpa [move] using this
      have h5 : ((box (j + m + 1) \ box j).card : ℝ) + (box j).card = (box (j + m + 1)).card := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card h4
      have h6 : ((box (j + m + 1) \ box (j + m)).card : ℝ) ≤ (box (j + m + 1) \ box j).card := by
        have h7 : box j ⊆ box (j + m) := by
          have := ball_mono 0 (show j ≤ j + m by omega)
          simpa [move] using this
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl h7)
      linarith only [h3, h5, h6]
    rw [Pressure.box_card, Pressure.box_card] at h2
    push_cast at h2 ⊢
    simp only [κ]
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * β)
    refine h8.trans_eq ?_
    ring
  obtain ⟨ρ, φ, hφ, hρ⟩ := CompactSpace.tendsto_subseq fun j => averaged (P j) 0 j
  have hs : IsTranslationInvariant ρ := stationary_of_averages (R := φ) hφ.tendsto_atTop hρ
  have hG : IsGibbsState β ρ := gibbs_of_averages (K := fun j => κ (φ j)) hg
    (hκ.comp hφ.tendsto_atTop) (fun j => hP (φ j)) hρ
  have hiV : Integrable V ν.toMeasure := Integrable.of_bound
    (measurable_free_pair β u.val x y).aestronglyMeasurable 1 (ae_of_all _ fun σ => by
      have h := free_pair_mem hβ.le u σ x y
      rw [Real.norm_of_nonneg h.1]
      exact h.2)
  have hVm : Measurable V := measurable_free_pair β u.val x y
  have hAi (z : Site) : Integrable (fun σ => A (shift z σ)) ν.toMeasure :=
    hint (hA.comp (continuous_shift z)) ν
  have hVi (z : Site) : Integrable (fun σ => V (shift z σ)) ν.toMeasure :=
    ((ht z).integrable_comp hiV.aestronglyMeasurable).mpr hiV
  have hstep (j : ℕ) (z : Site) (hz : z ∈ box j) :
      ∫ σ, ⟪(shift z σ x).val, (shift z σ y).val⟫_ℝ ∂(P j).toMeasure ≤
        (∫ σ, A σ ∂ν.toMeasure) + ∫ σ, V σ ∂ν.toMeasure := by
    have hmem (w : Site) (hw : w ∈ box m) : z + w ∈ Λ j := by
      simp only [Λ, box, Fintype.mem_piFinset, Finset.mem_Icc] at hz hw ⊢
      intro i
      have h1 := hz i
      have h2 := hw i
      rw [Pi.add_apply]
      push_cast
      constructor <;> omega
    have hc : Continuous fun σ : SpinConfiguration N => ⟪(shift z σ x).val, (shift z σ y).val⟫_ℝ :=
      continuous_spin_inner N (z + x) (z + y)
    rw [integral_loosened u β (Λ j) ν hc, ← integral_shift ht z hA.measurable,
      ← integral_shift ht z hVm, ← integral_add (hAi z) (hVi z)]
    refine integral_mono (hint (continuous_loose u β _ hc) ν)
      ((hAi z).add (hVi z)) fun σ => ?_
    have h1 : loose u β (Λ j) (fun σ => ⟪(shift z σ x).val, (shift z σ y).val⟫_ℝ) σ =
        A (shift z σ) + loose u β (Λ j)
          (fun τ => height u (τ (z + x)) * height u (τ (z + y))) σ := by
      have h2 (b : Sign.Assignment (Λ j)) : ⟪(shift z (assign u σ b) x).val,
          (shift z (assign u σ b) y).val⟫_ℝ = A (shift z σ) +
            height u (assign u σ b (z + x)) * height u (assign u σ b (z + y)) := by
        have h3 := congrFun (projection_assign u σ b)
        change ⟪(assign u σ b (z + x)).val, (assign u σ b (z + y)).val⟫_ℝ = _
        rw [Sign.inner_split u]
        refine congrArg (· + _) ?_
        change ⟪projection u (assign u σ b) (z + x), projection u (assign u σ b) (z + y)⟫_ℝ = _
        rw [h3, h3]
        rfl
      simp only [loose, h2, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_freeChance,
        mul_one]
    change loose u β (Λ j) _ σ ≤ A (shift z σ) + V (shift z σ)
    rw [h1, loose_pair u β σ (hmem x hx) (hmem y hy)]
    refine add_le_add le_rfl ?_
    simp only [V, amplitude_shift, free_shift]
    exact mul_le_mul_of_nonneg_left (freeBox_le_free _ _ _ _ _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  let I : C(SpinConfiguration N, ℝ) := ⟨fun σ => ⟪(σ x).val, (σ y).val⟫_ℝ, continuous_spin_inner N x y⟩
  have hle : ∫ σ, I σ ∂ρ.toMeasure ≤ (∫ σ, A σ ∂ν.toMeasure) + ∫ σ, V σ ∂ν.toMeasure := by
    refine le_of_tendsto' (((ProbabilityMeasure.continuous_integral_continuousMap I).tendsto ρ).comp
      hρ) fun j => ?_
    change ∫ σ, I σ ∂(averaged (P (φ j)) 0 (φ j)).toMeasure ≤ _
    rw [integral_averaged_continuous _ _ _ I.continuous]
    have hc := ball_nonempty 0 (φ j)
    have hcard : (0:ℝ) < (move 0 (box (φ j))).card := Nat.cast_pos.mpr hc.card_pos
    rw [inv_mul_le_iff₀ hcard, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => hstep (φ j) z ?_
    rwa [← zero_add z, mem_move] at hz
  have he : ∫ σ, I σ ∂ρ.toMeasure = ∫ σ, I σ ∂ν.toMeasure :=
    integral_inner_eq hN hβ hs hG ht hg x y
  have hIν : ∫ σ, I σ ∂ν.toMeasure = (∫ σ, A σ ∂ν.toMeasure) +
      ∫ σ, height u (σ x) * height u (σ y) ∂ν.toMeasure := by
    rw [← integral_add (hint hA ν) (hint (continuous_height_pair u x y) ν)]
    exact integral_congr_ae (ae_of_all _ hsplit)
  rw [he, hIν] at hle
  exact le_of_add_le_add_left hle

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
