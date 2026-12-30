module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Tail.Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The oscillation of the logarithmic likelihood ratio of the
ring records tends to zero within each digit cell.
The Haar volumes of the cells cancel from the ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Tail

open MeasureTheory Filter Real StatisticalMechanics UniqueCFT.Entropy
open scoped Topology
open Equator.Plane (data block block_disjoint)
open Equator.Prior (flat)
open Equator.Prior.Volume (Weight Config integrable Near width cell volume haar
  measurable_cell measurable_slot slot_congr width_nonneg cell_close flat_disjoint measure_split
  volume_nonneg)
open Equator.Prior.Amplitude.Schmidt (sum_cells integrable_bounded half_limit)
open Equator.Contact.Outer.Tail (ringWeight badMass)

variable (β : ℝ)
variable {n k : ℕ} {Z W : Finset Sweep.Site} {L : ℝ}

private theorem ring_near (hZ : flat Z ⊆ box n) (σ : Config) :
    Near (rate β n * width k) (UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z σ))
      (volume k Z (cell k Z σ) * (cube β n).dens (flat Z) σ) := by
  rw [UniqueCFT.Entropy.weight, data_real β hZ (measurableSet_cylinder _) (fun _ _ h => slot_congr h)]
  exact Near.integral (measurable_slot ..) (integrable ((cube β n).continuous_dens _) haar).integrableOn
    fun _ h => dens_close β (width_nonneg k) (cell_close h)

private theorem ring_pair_near (h : Disjoint Z W)
    (hZ : flat Z ⊆ box n) (hW : flat W ⊆ box n) (σ : Config) :
    Near (rate β n * width k)
      (ringWeight (data (sample β n)) (block_disjoint k h) (cell k Z σ) (cell k W σ))
      (volume k Z (cell k Z σ) * volume k W (cell k W σ) *
        (cube β n).dens (flat Z ∪ flat W) σ) := by
  let X := cell k Z ⁻¹' {cell k Z σ}
  let Y := cell k W ⁻¹' {cell k W σ}
  have hX : MeasurableSet X := measurable_slot ..
  have hY : MeasurableSet Y := measurable_slot ..
  rw [ringWeight, UniqueCFT.Entropy.weight, cylinder_split_symm,
    data_real β (Finset.union_subset hZ hW) ((measurableSet_cylinder _).inter (measurableSet_cylinder _))
      (fun _ _ ht => and_congr (slot_congr (fun _ hx => ht _ (Finset.mem_union_left _ hx)))
        (slot_congr (fun _ hx => ht _ (Finset.mem_union_right _ hx))))]
  change Near _ (∫ τ in X ∩ Y, (cube β n).dens (flat Z ∪ flat W) τ ∂haar) _
  have hvol : haar.real (X ∩ Y) = volume k Z (cell k Z σ) * volume k W (cell k W σ) :=
    measure_split hX hY (flat Z) (fun _ _ ht => slot_congr ht)
      (fun _ _ ht => slot_congr fun x hx => ht x (Finset.disjoint_right.mp (flat_disjoint h) hx))
  rw [← hvol]
  apply Near.integral (hX.inter hY) (integrable ((cube β n).continuous_dens _) haar).integrableOn
  intro τ ht
  apply dens_close β (width_nonneg k)
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact cell_close ht.1 x hx
  exact cell_close ht.2 x hx

private theorem bad_info (h : Disjoint Z W) (hZ : flat Z ⊆ box n) (hW : flat W ⊆ box n)
    (hk : 3 * (rate β n * width k) ≤ 1 / 2) (hL : 1 ≤ L) (σ : Config)
    (hb : exp L * UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z σ) * UniqueCFT.Entropy.weight (data (sample β n)) (cell k W σ) <
      ringWeight (data (sample β n)) (block_disjoint k h) (cell k Z σ) (cell k W σ)) :
    L / 2 < (cube β n).info (flat Z) (flat W) σ := by
  let e := rate β n * width k
  let a := UniqueCFT.Entropy.weight (data (sample β n)) (cell k Z σ)
  let b := UniqueCFT.Entropy.weight (data (sample β n)) (cell k W σ)
  let c := ringWeight (data (sample β n)) (block_disjoint k h) (cell k Z σ) (cell k W σ)
  let u := volume k Z (cell k Z σ)
  let v := volume k W (cell k W σ)
  let f := (cube β n).dens (flat Z) σ
  let g := (cube β n).dens (flat W) σ
  let d := (cube β n).dens (flat Z ∪ flat W) σ
  have hf : 0 < f := (cube β n).dens_pos _ _
  have hg : 0 < g := (cube β n).dens_pos _ _
  have hd : 0 < d := (cube β n).dens_pos _ _
  have hu : 0 ≤ u := volume_nonneg _
  have hv : 0 ≤ v := volume_nonneg _
  have ha : 0 ≤ a := weight_nonneg _ _
  have hb₀ : 0 ≤ b := weight_nonneg _ _
  have hn₁ := (ring_near β hZ σ (k := k)).2
  have hn₂ := (ring_near β hW σ (k := k)).2
  have hn₃ := (ring_pair_near β h hZ hW σ (k := k)).1
  have hh : exp L * (u * f) * (v * g) < exp (3 * e) * ((u * v) * d) := calc
    _ ≤ exp L * (exp e * a) * (exp e * b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn₁ (exp_pos _).le) hn₂ (mul_nonneg hv hg.le)
        (mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le ha))
    _ = exp (2 * e) * (exp L * a * b) := by rw [two_mul, exp_add]; ring
    _ < exp (2 * e) * c := mul_lt_mul_of_pos_left hb (exp_pos _)
    _ ≤ exp (2 * e) * (exp e * ((u * v) * d)) := mul_le_mul_of_nonneg_left hn₃ (exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← exp_add, show 2 * e + e = 3 * e by ring]
  have hs : exp (L - 3 * e) * (f * g) < d := by
    have he : exp (3 * e) * exp (L - 3 * e) = exp L := by
      rw [← exp_add]
      congr 1
      ring
    have h' : (exp (3 * e) * (u * v)) * (exp (L - 3 * e) * (f * g)) <
        (exp (3 * e) * (u * v)) * d := by
      convert hh using 1
      · rw [← he]
        ring
      · ring
    exact lt_of_mul_lt_mul_left h' (mul_nonneg (exp_pos _).le (mul_nonneg hu hv))
  have hh' := (lt_log_iff_exp_lt (div_pos hd (mul_pos hf hg))).mpr
    ((lt_div_iff₀ (mul_pos hf hg)).mpr hs)
  rw [log_div hd.ne' (mul_pos hf hg).ne', log_mul hf.ne' hg.ne'] at hh'
  rw [Weight.info, Finset.disjoint_iff_inter_eq_empty.mp (flat_disjoint h), Weight.dens_empty, log_one]
  change L / 2 < log d + 0 - log f - log g
  change 3 * e ≤ 1 / 2 at hk
  linarith only [hL, hk, hh']

theorem ratio {p K : ℝ} (hp : 0 ≤ p) (h : Disjoint Z W)
    (hZ : flat Z ⊆ box n) (hW : flat W ⊆ box n)
    (hm : (∫ σ, (max 0 (Equator.Prior.point (sample β n) ∅ (flat Z) (flat W) σ))^p
      ∂(sample β n).toMeasure) ≤ K^p) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, 1 ≤ L →
      badMass (ringWeight (data (sample β n)) (block_disjoint k h))
        (UniqueCFT.Entropy.weight (data (sample β n))) (UniqueCFT.Entropy.weight (data (sample β n))) L ≤ (K^p * (2 : ℝ)^p) / L^p := by
  have hw : Tendsto (fun k => 3 * (rate β n * width k)) atTop (𝓝 0) := by
    convert half_limit (3 * rate β n * (2 * π)) using 1
    ext k
    simp only [width]
    ring
  filter_upwards [hw.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
  intro L hL
  classical
  let μ := (sample β n).toMeasure
  let ν := data (sample β n)
  let F := fun σ : Config => (cell k Z σ, cell k W σ)
  let w := ringWeight ν (block_disjoint k h)
  let H := fun (i : UniqueCFT.Entropy.Pattern (block k Z) × UniqueCFT.Entropy.Pattern (block k W)) =>
    if exp L * UniqueCFT.Entropy.weight ν i.1 * UniqueCFT.Entropy.weight ν i.2 < w i.1 i.2 then (1 : ℝ) else 0
  let G := fun σ : Config => max 0 ((cube β n).info (flat Z) (flat W) σ)
  have hF : Measurable F := (measurable_cell k Z).prodMk (measurable_cell k W)
  have hi : Integrable (H ∘ F) μ :=
    integrable_bounded (L := 1) ((measurable_of_countable H).comp hF) fun σ => by
      simp only [Function.comp_apply, H]
      split <;> norm_num
  have hmass (i : UniqueCFT.Entropy.Pattern (block k Z)) (j : UniqueCFT.Entropy.Pattern (block k W)) :
      μ.real (F ⁻¹' {(i,j)}) = w i j := by
    dsimp only [w, ν]
    rw [eq_comm, ringWeight, UniqueCFT.Entropy.weight, cylinder_split_symm, data, ProbabilityMeasure.toMeasure_map,
      measureReal_def, Measure.map_apply Equator.Plane.measurable_word
        ((measurableSet_cylinder _).inter (measurableSet_cylinder _))]
    have he : Equator.Plane.word ⁻¹' (cylinder i ∩ cylinder j) = F ⁻¹' {(i,j)} := by
      ext σ
      change (cell k Z σ = i ∧ cell k W σ = j) ↔ (cell k Z σ, cell k W σ) = (i,j)
      simp only [Prod.mk.injEq]
    rw [he, measureReal_def]
  have hint : badMass w (UniqueCFT.Entropy.weight ν) (UniqueCFT.Entropy.weight ν) L = ∫ σ, (H ∘ F) σ ∂μ := by
    rw [← sum_cells hF hi, Fintype.sum_prod_type, badMass]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [setIntegral_congr_fun (hF (measurableSet_singleton (i,j)))
      (show Set.EqOn (H ∘ F) (fun _ => H (i,j)) (F ⁻¹' {(i,j)}) from fun σ hs => by
        have he : F σ = (i,j) := hs
        exact congrArg H he), setIntegral_const, smul_eq_mul, hmass]
    unfold H
    split <;> simp
  have hpoint : ∀ᵐ σ ∂μ, Equator.Prior.point (sample β n) ∅ (flat Z) (flat W) σ =
      (cube β n).info (flat Z) (flat W) σ := by
    simpa only [Finset.empty_union] using
      (point_eq β (Finset.empty_subset _) hZ hW (flat_disjoint h))
  have hG : Continuous G := continuous_const.max ((cube β n).continuous_info _ _)
  have hGi : Integrable (fun σ => G σ ^ p) μ :=
    integrable (hG.rpow_const fun _ => Or.inr hp) μ
  have hGm : (∫ σ, (max 0 (Equator.Prior.point (sample β n) ∅ (flat Z) (flat W) σ))^p ∂μ) =
      ∫ σ, G σ ^ p ∂μ := integral_congr_ae (hpoint.mono fun σ hs => by simp only [G, hs])
  have h' : (∫ σ, G σ ^ p ∂μ) ≤ K^p := hGm ▸ hm
  have hLp : 0 < L / 2 := half_pos (zero_lt_one.trans_le hL)
  have hcmp : (∫ σ, (H ∘ F) σ ∂μ) ≤ ∫ σ, G σ ^ p / (L/2)^p ∂μ := by
    apply integral_mono hi (hGi.div_const _)
    intro σ
    simp only [Function.comp_apply, H, F]
    split_ifs with hs
    · rw [le_div_iff₀ (rpow_pos_of_pos hLp _), one_mul]
      exact rpow_le_rpow hLp.le ((bad_info β h hZ hW hk hL σ hs).le.trans (le_max_right _ _)) hp
    exact div_nonneg (rpow_nonneg (le_max_left _ _) _) (rpow_nonneg hLp.le _)
  calc
    _ = _ := hint
    _ ≤ _ := hcmp
    _ = (∫ σ, G σ ^ p ∂μ) / (L/2)^p := integral_div _ _
    _ ≤ K^p / (L/2)^p := div_le_div_of_nonneg_right h' (rpow_nonneg hLp.le _)
    _ = _ := by rw [div_rpow (zero_lt_one.trans_le hL).le (by norm_num : (0 : ℝ) ≤ 2),
      div_div_eq_mul_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Tail
end
