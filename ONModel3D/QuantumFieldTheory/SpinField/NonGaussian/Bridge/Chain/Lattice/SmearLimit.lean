module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Smear
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The lattice sums of separated words against continuous profiles converge to the integral of the limiting word. The only additional input is an integrable envelope on the configurations without coincidences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation
open Harmonic (Label kernel kernel_nonneg)
open Harmonic.Limit (Joint value sample window window_compact window_injective in_window)
open Harmonic.Spatial (point index unit unit_pos Lift)
open scoped Topology
variable {κ l : Type} [Fintype κ] [Fintype l] {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {n : ℕ}

/-- Almost every tuple is separated and avoids finitely many separated points. -/
theorem ae_separated {Z : l → Point 2} (hZ : Function.Injective Z) :
    ∀ᵐ X : κ → Point 2, Function.Injective (Sum.elim X Z) := by
  classical
  have h₁ : ∀ i j : κ, i ≠ j → ∀ᵐ X : κ → Point 2, X i ≠ X j := by
    intro i j hij
    let S : Submodule ℝ (κ → Point 2) := LinearMap.ker
      ((LinearMap.proj i : (κ → Point 2) →ₗ[ℝ] Point 2) - LinearMap.proj j)
    have hS : S ≠ ⊤ := by
      intro h
      have hm : (Pi.single i 1 : κ → Point 2) ∈ S := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.proj_apply,LinearMap.proj_apply,
        Pi.single_eq_same,Pi.single_eq_of_ne hij.symm,sub_zero] at hm
      exact one_ne_zero hm
    have hz := Measure.addHaar_submodule volume S hS
    rw [ae_iff]
    refine measure_mono_null (fun X hX => ?_) hz
    rw [mem_ofPred_eq,not_not] at hX
    exact LinearMap.mem_ker.mpr (by simp [hX])
  have h₂ : ∀ (i : κ) (j : l), ∀ᵐ X : κ → Point 2, X i ≠ Z j := fun i j => by
    rw [ae_iff]
    have hp := Measure.pi_hyperplane (fun _ : κ => (volume : Measure (Point 2))) i (Z j)
    rw [← volume_pi] at hp
    simpa only [ne_eq,not_not] using hp
  have h₁' : ∀ᵐ X : κ → Point 2, ∀ i j : κ, i ≠ j → X i ≠ X j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases hij : i = j
      · exact .of_forall fun _ h => (h hij).elim
      · exact (h₁ i j hij).mono fun _ h _ => h
  filter_upwards [h₁',ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h₂ i j] with X h h'
  exact Sum.elim_injective.mpr ⟨fun i j hij => by_contra fun hn => h i j hn hij,hZ,h'⟩

theorem window_mono {ι : Type} [Fintype ι] : Monotone (window ι) := by
  intro m n h X hX
  refine ⟨Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h) hX.1,fun i j hij => le_trans ?_ (hX.2 i j hij)⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem support_finite (n : ℕ) {p : κ → Point 2 → ℝ} {R : ℝ} (hs : ∀ k X, p k X ≠ 0 → ‖X‖ ≤ R)
    (q : κ ⊕ l → Label) (z : l → Site) :
    ∃ S : Finset (κ → Site), ∀ x ∉ S, integrand ν n p q z x = 0 := by
  classical
  refine ⟨Fintype.piFinset fun _ => box (Nat.ceil (R*2^n)),fun x hx => ?_⟩
  rw [Fintype.mem_piFinset,not_forall] at hx
  obtain ⟨k,hk⟩ := hx
  rw [integrand,Finset.prod_eq_zero (Finset.mem_univ k),zero_mul]
  by_contra hn
  have h := hs k _ hn
  rw [Harmonic.Volume.snap_norm,div_le_iff₀ (by positivity)] at h
  exact hk (Critical.mem_box_norm.mpr (h.trans (Nat.le_ceil _)))

theorem smear_eq (n : ℕ) {p : κ → Point 2 → ℝ} {R : ℝ} (hs : ∀ k X, p k X ≠ 0 → ‖X‖ ≤ R)
    (q : κ ⊕ l → Label) (z : l → Site) :
    Integrable (fun X => integrand ν n p q z (cells n X)) ∧
      smear ν n p q z = ∫ X, integrand ν n p q z (cells n X) := by
  obtain ⟨S,hS⟩ := support_finite (ν := ν) n hs q z
  obtain ⟨h₁,h₂⟩ := grid_integral n _ S hS
  exact ⟨h₁,by rw [h₂,smear,tsum_eq_sum hS]⟩

theorem measurable_weighted_limit [f.NeBot] (h : Joint ν η f v) {p : κ → Point 2 → ℝ}
    (hp : ∀ k, Continuous (p k)) (q : κ ⊕ l → Label) {Z : l → Point 2} (hZ : Function.Injective Z) :
    AEStronglyMeasurable (fun X => weighted ν f v p q (Sum.elim X Z)) volume := by
  let W (m : ℕ) : Set (κ → Point 2) := {X | Sum.elim X Z ∈ window (κ ⊕ l) m}
  have hc : Continuous fun X : κ → Point 2 => (Sum.elim X Z : κ ⊕ l → Point 2) :=
    continuous_pi fun i => by
      cases i with
      | inl k => exact continuous_apply k
      | inr k => exact continuous_const
  have hw (m) : MeasurableSet (W m) := ((window_compact _ m).isClosed.preimage hc).measurableSet
  have hP : Continuous fun Y : κ ⊕ l → Point 2 => ∏ k, p k (Y (.inl k)) := by fun_prop
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun m => (W m).indicator fun X => weighted ν f v p q (Sum.elim X Z)) (fun m => ?_) ?_
  · refine (aestronglyMeasurable_indicator_iff (hw m)).mpr (ContinuousOn.aestronglyMeasurable ?_ (hw m))
    exact (hP.continuousOn.mul (h.continuous q fun _ hY => window_injective hY)).comp hc.continuousOn
      fun X hX => hX
  · filter_upwards [ae_separated (κ := κ) hZ] with X hX
    obtain ⟨m,hm⟩ := in_window hX
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    exact (indicator_of_mem (show X ∈ W k from window_mono hk hm)
      fun X => weighted ν f v p q (Sum.elim X Z)).symm

/-- Convergence of the smeared words. -/
theorem smear_limit [f.NeBot] (h : Joint ν η f v) {p : κ → Point 2 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hp : ∀ k, Continuous (p k)) (hs : ∀ k X, p k X ≠ 0 → ‖X‖ ≤ R) (q : κ ⊕ l → Label)
    {z : α → l → Site} {Z : l → Point 2} (hz : Lift f v z Z) (hZ : Function.Injective Z)
    {B : (κ → Point 2) → ℝ} (hB : IntegrableOn B (Metric.closedBall 0 (R+1)))
    (hB₀ : 0 ≤ B)
    (hb : ∀ᶠ a in f, ∀ X ∈ Metric.closedBall (0 : κ → Point 2) (R+1), Function.Injective (Sum.elim X Z) →
      (∀ k, p k (point (v a) (cells (v a) X k)) ≠ 0) → kernel ν (2^(v a)) q (Sum.elim (cells (v a) X) (z a)) ≤ B X) :
    Integrable (fun X => weighted ν f v p q (Sum.elim X Z)) ∧
    Tendsto (fun a => smear ν (v a) p q (z a)) f
      (𝓝 (∫ X, weighted ν f v p q (Sum.elim X Z))) := by
  let K := Metric.closedBall (0 : κ → Point 2) (R+1)
  let W (m : ℕ) : Set (κ → Point 2) := {X | Sum.elim X Z ∈ window (κ ⊕ l) m}
  have hc : Continuous fun X : κ → Point 2 => (Sum.elim X Z : κ ⊕ l → Point 2) :=
    continuous_pi fun i => by
      cases i with
      | inl k => exact continuous_apply k
      | inr k => exact continuous_const
  have hb' (k : κ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ X, |p k X| ≤ M := by
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Point 2) R).exists_bound_of_continuousOn (hp k).continuousOn
    refine ⟨|M|,abs_nonneg M,fun X => ?_⟩
    by_cases hX : p k X = 0
    · rw [hX,abs_zero]; exact abs_nonneg M
    · exact (hM X (mem_closedBall_zero_iff.mpr (hs k X hX))).trans (le_abs_self M)
  choose M hM₀ hM using hb'
  have hprod (Y : κ → Point 2) : |∏ k, p k (Y k)| ≤ ∏ k, M k := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => hM k (Y k)
  have hD : 0 ≤ ∏ k, M k := Finset.prod_nonneg fun k _ => hM₀ k
  have hzero (Y X : κ → Point 2) (hX : X ∉ K) (hd : ∀ k, ‖Y k - X k‖ ≤ 1) : ∏ k, p k (Y k) = 0 := by
    obtain ⟨k,hk⟩ : ∃ k, R+1 < ‖X k‖ := by
      by_contra! hn
      exact hX (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (by linarith only [hR])).mpr hn))
    refine Finset.prod_eq_zero (Finset.mem_univ k) (by_contra fun hn => ?_)
    have h₁ := hs k _ hn
    have h₂ := norm_le_norm_sub_add (X k) (Y k)
    rw [norm_sub_rev] at h₂
    linarith only [hk,h₁,h₂,hd k]
  let F (a : α) (X : κ → Point 2) := integrand ν (v a) p q (z a) (cells (v a) X)
  let G (X : κ → Point 2) := weighted ν f v p q (Sum.elim X Z)
  have hF₀ (a : α) (X : κ → Point 2) (hX : X ∉ K) : F a X = 0 := by
    unfold F
    rw [integrand,hzero (fun k => point (v a) (cells (v a) X k)) X hX fun k =>
      (Harmonic.Volume.snap ..).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))),zero_mul]
  have hG₀ (X : κ → Point 2) (hX : X ∉ K) : G X = 0 := by
    change (∏ k, p k (X k)) * _ = 0
    rw [hzero X X hX fun k => by rw [sub_self,norm_zero]; exact zero_le_one,zero_mul]
  have hi (a : α) := smear_eq (ν := ν) (v a) hs q (z a)
  have hsep : ∀ᵐ X ∂volume.restrict K, X ∈ K ∧ Function.Injective (Sum.elim X Z) :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).and (ae_restrict_of_ae (ae_separated hZ))
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hb₁ : ∀ᶠ a in f, ∀ X ∈ K, Function.Injective (Sum.elim X Z) → |F a X| ≤ (∏ k, M k) * B X := by
    filter_upwards [hb] with a ha X hX hj
    unfold F
    rw [integrand,abs_mul,abs_of_nonneg (kernel_nonneg h.free ..)]
    by_cases hz : ∏ k, p k (point (v a) (cells (v a) X k)) = 0
    · rw [hz,abs_zero,zero_mul]
      exact mul_nonneg hD (hB₀ X)
    exact mul_le_mul (hprod _) (ha X hX hj fun k => Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ k))
      (kernel_nonneg h.free ..) hD
  have hg₁ : ∀ᵐ X ∂volume.restrict K, |G X| ≤ (∏ k, M k) * B X := by
    filter_upwards [hsep] with X hX
    obtain ⟨m,hm⟩ := in_window hX.2
    have ht := (uniform_smear h hp q hz m).tendsto_at hm
    exact le_of_tendsto ht.abs (hb₁.mono fun a ha => ha X hX.1 hX.2)
  have hG := (measurable_weighted_limit h hp q hZ)
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun X hX => by_contra fun hn =>
    hX (hG₀ X hn)).mp ((hB.const_mul _).mono' hG.restrict hg₁),?_⟩
  have hlim := exhaust (f := f) (F := F) (G := G) (μ := volume.restrict K)
    (B := fun X => (∏ k, M k) * B X) W
    (fun m => ((window_compact _ m).isClosed.preimage hc).measurableSet)
    (fun m n hmn X hX => window_mono hmn hX) (hsep.mono fun X hX => in_window hX.2) (hB.const_mul _)
    (.of_forall fun a => (hi a).1.aestronglyMeasurable.restrict)
    hG.restrict (hb₁.mono fun a ha => hsep.mono fun X hX => ha X hX.1 hX.2)
    hg₁ (uniform_smear h hp q hz)
  · have hd (H : (κ → Point 2) → ℝ) (hH : ∀ X ∉ K, H X = 0) : ∫ X in K, H X = ∫ X, H X :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hH
    rw [hd G hG₀] at hlim
    refine hlim.congr fun a => ?_
    rw [hd (F a) (hF₀ a)]
    exact (hi a).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
