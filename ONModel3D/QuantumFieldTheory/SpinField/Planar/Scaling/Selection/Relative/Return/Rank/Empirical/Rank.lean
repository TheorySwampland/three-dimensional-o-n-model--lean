module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Kernel

/-! Turn the empirical bridge into products of measurable
coefficients and measure its error in the actual joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory Finset
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Stress.Fixed.Construction.Displacement.Report.Layer (cmi)
open Equator.Window.Bridge (Split)

variable {Ω S Z U V W : Finset Site}

theorem free_rank (hβ : 0 ≤ betaChi) (hZ : Z ⊆ Ω) (hV : V ⊆ Ω) (hU : U ⊆ Ω) (hW : W ⊆ Ω)
    (hν : InRegion betaChi S (XY.freeLaw betaChi Ω))
    (hZS : Z ⊆ S) (hVS : V ⊆ S) (hUS : U ⊆ S) (hWS : W ⊆ S)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hZW : Disjoint Z W)
    (hVU : Disjoint (Z ∪ V) U) (hVW : Disjoint (Z ∪ V) W) (hWU : Disjoint (Z ∪ W) U)
    {I : Finset ↥Ω} (hs : Split (freeGraph hβ Ω) (observedSites Ω (Z ∪ V)) I)
    (hleft : ∀ i : ↥U, (⟨i.val,hU i.property⟩ : ↥Ω) ∈ I)
    (hright : ∀ i : ↥W, (⟨i.val,hW i.property⟩ : ↥Ω) ∉ I)
    {C η : ℝ} (hη : 0 < η)
    (h₁ : cmi (XY.freeLaw betaChi Ω) Z U V ≤ C)
    (h₂ : cmi (XY.freeLaw betaChi Ω) Z W V ≤ C) :
    let ν := XY.freeLaw betaChi Ω
    ∃ (f : Fin (count C η) → Pattern 2 Z × Pattern 2 U → ℝ)
      (g : Fin (count C η) → Pattern 2 Z × Pattern 2 W → ℝ),
      (∀ i, Measurable (f i)) ∧ (∀ i, Measurable (g i)) ∧
      (∀ i x, 0 ≤ f i x ∧ f i x ≤ threshold C η) ∧
      (∀ i x, 0 ≤ g i x ∧ g i x ≤ threshold C η) ∧
      (∫ σ, |1 - (∑ i, f i (read Z σ,read U σ)*g i (read Z σ,read W σ)) /
        cornerRatio ν betaChi hZU hZW hWU (read Z σ,read U σ,read W σ)| ∂ν.toMeasure) ≤ η := by
  let ν := XY.freeLaw betaChi Ω
  let s := windowDensity 2 Z (betaChi,ν)
  let p := conditionalDensity ν betaChi hZU
  let q := conditionalDensity ν betaChi hZV
  let r := conditionalDensity ν betaChi hZW
  let A := cornerRatio ν betaChi hZU hZV hVU
  let B := cornerRatio ν betaChi hZW hZV hVW
  let K := cornerRatio ν betaChi hZU hZW hWU
  let M := threshold C η
  let n := count C η
  have hM : 0 < M := Real.exp_pos _
  have hs₀ : ∀ z, 0 < s z := windowDensity_pos _ _
  have hp₀ : ∀ x, 0 < p x := conditional_positive ν hZU
  have hq₀ : ∀ x, 0 < q x := conditional_positive ν hZV
  have hr₀ : ∀ x, 0 < r x := conditional_positive ν hZW
  have hA₀ : ∀ x, 0 < A x := corner_positive ν hZU hZV hVU
  have hB₀ : ∀ x, 0 < B x := corner_positive ν hZW hZV hVW
  have hK₀ : ∀ x, 0 < K x := corner_positive ν hZU hZW hWU
  have hs₁ : (∫ z, s z ∂reference 2 Z) = 1 := integral_windowDensity_one (hν _ hZS).window
  have hp₁ := conditional_mass ν hν hZS hUS hZU
  have hq₁ := conditional_mass ν hν hZS hVS hZV
  have hr₁ := conditional_mass ν hν hZS hWS hZW
  have hA₁ := ratio_column ν hν hZS hUS hVS hZU hZV hVU
  have hB₁ := ratio_column ν hν hZS hWS hVS hZW hZV hVW
  have : Nonempty (Pattern 2 V) := ⟨fun _ => XY.axis⟩
  obtain ⟨u,hu,he⟩ := approximate_mixture (reference 2 Z) (reference 2 U) (reference 2 V)
    (reference 2 W) s.continuous p.continuous q.continuous r.continuous A.continuous B.continuous
    (fun x => (hs₀ x).le) (fun x => (hp₀ x).le) (fun x => (hq₀ x).le) (fun x => (hr₀ x).le)
    (fun x => (hA₀ x).le) (fun x => (hB₀ x).le) hs₁ hp₁ hq₁ hr₁ hA₁ hB₁ hη
    ((entropy_eq_cmi ν hν hZS hUS hVS hZU hZV hVU).trans_le h₁)
    ((entropy_eq_cmi ν hν hZS hWS hVS hZW hZV hVW).trans_le h₂)
  let f (i : Fin n) (x : Pattern 2 Z × Pattern 2 U) := (n:ℝ)⁻¹ * cut M A (x.1,x.2,u x.1 i)
  let g (i : Fin n) (x : Pattern 2 Z × Pattern 2 W) := cut M B (x.1,x.2,u x.1 i)
  have hUmeas (i : Fin n) : Measurable (fun z => u z i) := (measurable_pi_apply i).comp hu
  have hf (i : Fin n) : Measurable (f i) := measurable_const.mul
    ((A.continuous.measurable.comp (measurable_fst.prodMk
      (measurable_snd.prodMk ((hUmeas i).comp measurable_fst)))).min measurable_const)
  have hg (i : Fin n) : Measurable (g i) :=
    (B.continuous.measurable.comp (measurable_fst.prodMk
      (measurable_snd.prodMk ((hUmeas i).comp measurable_fst)))).min measurable_const
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (count_pos C η)
  have hf₀ (i : Fin n) (x) : 0 ≤ f i x ∧ f i x ≤ M := by
    have hh : 0 ≤ cut M A (x.1,x.2,u x.1 i) := le_min (hA₀ _).le hM.le
    exact ⟨mul_nonneg (by positivity) hh,
      (mul_le_of_le_one_left hh (inv_le_one_of_one_le₀ hn)).trans (min_le_right _ _)⟩
  have hg₀ (i : Fin n) (x) : 0 ≤ g i x ∧ g i x ≤ M :=
    ⟨le_min (hB₀ _).le hM.le,min_le_right _ _⟩
  refine ⟨f,g,hf,hg,hf₀,hg₀,?_⟩
  let L (x : Pattern 2 Z × Pattern 2 U × Pattern 2 W) := ∑ i, f i (x.1,x.2.1) * g i (x.1,x.2.2)
  have hL : Measurable L := Finset.measurable_sum _ fun i _ =>
    ((hf i).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((hg i).comp (measurable_fst.prodMk measurable_snd.snd))
  have hL₀ (x) : 0 ≤ L x := sum_nonneg fun i _ => mul_nonneg (hf₀ i _).1 (hg₀ i _).1
  have hLM (x) : L x ≤ (n:ℝ)*M^2 := by
    calc
      _ ≤ ∑ _i : Fin n, M*M := sum_le_sum fun i _ =>
        mul_le_mul (hf₀ i _).2 (hg₀ i _).2 (hg₀ i _).1 hM.le
      _ = _ := by simp [pow_two]
  let J (x : Pattern 2 Z × Pattern 2 U × Pattern 2 W) := |1-L x/K x|
  have hJ : Measurable J := (measurable_const.sub (hL.div K.continuous.measurable)).abs
  change (∫ σ, J (read Z σ,read U σ,read W σ) ∂ν.toMeasure) ≤ η
  rw [triple_integral ν hν hZS hUS hWS hZW hWU hJ]
  have hd (x) : J x * tripleDensity ν betaChi hZW hWU x = weight s p r x * |K x-L x| := by
    rw [← weight_mul_ratio ν hZU hZW hWU]
    unfold J
    have hh : 1-L x/K x = (K x-L x)/K x := by field_simp [(hK₀ x).ne']
    rw [hh,abs_div,abs_of_pos (hK₀ x)]
    field_simp [(hK₀ x).ne']
    ring
  simp_rw [hd]
  let μ := (reference 2 Z).prod ((reference 2 U).prod (reference 2 W))
  have hw := continuous_weight s.continuous p.continuous r.continuous
  have hi : Integrable (fun x => weight s p r x * |K x-L x|) μ := by
    have hi' : Integrable (fun x => weight s p r x*(|K x| + (n:ℝ)*M^2)) μ :=
      (hw.mul (K.continuous.abs.add continuous_const)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    refine hi'.mono' (hw.measurable.mul (K.continuous.measurable.sub hL).abs).aestronglyMeasurable
      (.of_forall fun x => ?_)
    have hn₀ : 0 ≤ weight s p r x := mul_nonneg (hs₀ _).le (mul_nonneg (hp₀ _).le (hr₀ _).le)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn₀ (abs_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hn₀
    calc
      _ ≤ |K x|+|L x| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (K x) (-L x)
      _ ≤ _ := by rw [abs_of_nonneg (hL₀ x)]; exact add_le_add_right (hLM x) _
  rw [integral_prod _ hi]
  have hcompute (z : Pattern 2 Z) (x : Pattern 2 U × Pattern 2 W) :
      K (z,x) = mean (reference 2 V) q (combined A B) z x :=
    free_bridge hβ hZ hV hU hW hν hZS hVS hUS hWS hZU hZV hZW hVU hVW hWU hs hleft hright z x.1 x.2
  have hsample (z : Pattern 2 Z) (x : Pattern 2 U × Pattern 2 W) :
      L (z,x) = sample (combined (cut M A) (cut M B)) z x (u z) := by
    dsimp only [L,f,g,sample,combined]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  have hweight (z : Pattern 2 Z) (x : Pattern 2 U × Pattern 2 W) :
      weight s p r (z,x)*|K (z,x)-L (z,x)| =
        s z*(ends p r (z,x)*|K (z,x)-L (z,x)|) := by
    simp only [weight,ends,mul_assoc]
  simp_rw [hweight,hcompute,hsample,integral_const_mul]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
