module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Limits

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Aligned.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Aligned.Limits.Reading
import Mathlib.Tactic.Linarith

/-! Weights in the magnetic closure of small rectangle pieces have bounded conditional
predictors for tests on separated compact sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Strong.Mesh (field)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one measurable_clip)
open scoped Topology

/-- Arbitrarily fine magnetic pieces suffice even when the two observation sets are compact
and the limiting weight is given only as an element of the magnetic (L^2) space. -/
theorem aligned_prediction_limits {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {C Z H : Set ℂ} (hC : IsCompact C) (hZ : IsCompact Z) (hCZ : Disjoint C Z)
    {ℱ : Ultrafilter ι} {j : ι → ℕ} {d W : ι → Config → ℝ} {D : ℕ → MeasurableSpace Config}
    (hd : ∀ p, Measurable[sampledInformation (a (j p)) C] (d p))
    (hdb : ∀ p x, 0 ≤ d p x ∧ d p x ≤ 1) (hWm : ∀ p, Measurable (W p))
    (hWb : ∀ p x, 0 ≤ W p x ∧ W p x ≤ 1)
    (happrox : ∃ w : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun p => ∫ x, |W p (π (j p) x) - w (g x)| ∂ρ) ℱ (𝓝 0) ∧
      ∀ δ > 0, w ∈ closure (pieces r H δ))
    (hDZ : ∀ n, D n ≤ sampledInformation (a n) Z)
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ β μ π g D J)
    (hℱ : Tendsto j ℱ atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Field 2 → ℝ, Measurable[J] F ∧ (∀ φ, 0 ≤ F φ ∧ F φ ≤ 1) ∧
      ∀ᶠ p in ℱ, (∫ x, |((XY.freeState (β (j p))).toMeasure[fun σ => d p σ * W p σ | D (j p)]) (π (j p) x) -
        F (g x)| ∂ρ) ≤ ε := by
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  let η := ε / 6
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨w,hWlim,hclose⟩ := happrox
  obtain ⟨δ,hδ,hgroup⟩ := pieces_grouped r hS hR hC hZ hCZ
  obtain ⟨y,hy,hydist⟩ := Metric.mem_closure_iff.mp (hclose δ hδ) η hη
  obtain ⟨U,V,hoU,hoV,hbU,hbV,hUV,hCU,hZV,hyM⟩ := hgroup hy
  obtain ⟨v,hvm,hyv⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hyM
  have hvLp : MemLp v 2 μ.toMeasure := (memLp_congr_ae hyv).mp (Lp.memLp y)
  have hvm' : Measurable v :=
    hvm.measurable.mono (sup_le (rectangleRecord_le μ U) (rectangleRecord_le μ V)) le_rfl
  have hstat : (∫ x, |w (g x) - v (g x)| ∂ρ) < η := by
    calc
      _ = ∫ x, |w (g x) - y (g x)| ∂ρ := by
        apply integral_congr_ae
        filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp hyv] with x hx
        change y (g x) = v (g x) at hx
        exact congrArg (fun t => |w (g x) - t|) hx.symm
      _ = ∫ φ, |w φ - y φ| ∂μ.toMeasure := by
        have hmeas : AEStronglyMeasurable (fun φ => |w φ - y φ|) μ.toMeasure := by
          simpa only [Real.norm_eq_abs,Pi.sub_apply] using
            AEStronglyMeasurable.norm ((Lp.memLp w).sub (Lp.memLp y)).aestronglyMeasurable
        have hmap {f : Field 2 → ℝ} (hf : AEStronglyMeasurable f μ.toMeasure) :
            (∫ x, f (g x) ∂ρ) = ∫ φ, f φ ∂μ.toMeasure := by
          rw [← r.field.map_eq] at hf ⊢
          exact (integral_map r.field.measurable.aemeasurable hf).symm
        exact hmap hmeas
      _ ≤ ‖w - y‖ := integral_abs_sub_le_lp w y
      _ < η := by simpa only [dist_eq_norm,norm_sub_rev] using hydist
  obtain ⟨P,hPm,hPb,hPlim⟩ := rectangleRecord_recover_clip r hi hoU hoV hvm.measurable hvLp
  let W₀ (p : ι) := P (j p)
  have hW₀m (p : ι) : Measurable (W₀ p) := hPm (j p)
  have hW₀b (p : ι) (σ : Config) : 0 ≤ W₀ p σ ∧ W₀ p σ ≤ 1 := hPb (j p) σ
  have hApprox₀ : ∃ v₀ : Field 2 → ℝ, Measurable[rectangleRecord μ U ⊔ rectangleRecord μ V] v₀ ∧
      (∀ φ, 0 ≤ v₀ φ ∧ v₀ φ ≤ 1) ∧
      Tendsto (fun p => ∫ x, |W₀ p (π (j p) x) - v₀ (g x)| ∂ρ) ℱ (𝓝 0) :=
    ⟨Recovery.Relay.Label.clip ∘ v,measurable_clip.comp hvm.measurable,fun φ => ⟨clip_nonneg _,clip_le_one _⟩,
      hPlim.comp hℱ⟩
  obtain ⟨F,hFm,hFb,hFe⟩ := aligned_prediction_weighted r hS hR ht he hi
    hoU hbU hoV hbV hUV (fun p => (hd p).mono (sampledInformation_mono _ hCU) le_rfl)
    hdb hW₀m hW₀b hApprox₀ (fun n => (hDZ n).trans (sampledInformation_mono _ hZV)) hD hℱ
    (half_pos hε)
  refine ⟨F,hFm,hFb,?_⟩
  filter_upwards [hWlim.eventually_lt_const hη,hℱ.eventually (hPlim.eventually_lt_const hη),hFe] with
    p hp₀ hp₁ hpF
  let A (σ : Config) := d p σ * W p σ
  let A₀ (σ : Config) := d p σ * W₀ p σ
  have hdi : Measurable (d p) := (hd p).mono (Recovery.Cell.information_le _) le_rfl
  have hAi : Integrable A (XY.freeState (β (j p))).toMeasure :=
    (mem_unit (hdi.mul (hWm p)) fun σ => ⟨mul_nonneg (hdb p σ).1 (hWb p σ).1,
      (mul_le_of_le_one_right (hdb p σ).1 (hWb p σ).2).trans (hdb p σ).2⟩).integrable one_le_two
  have hA₀i : Integrable A₀ (XY.freeState (β (j p))).toMeasure :=
    (mem_unit (hdi.mul (hW₀m p)) fun σ => ⟨mul_nonneg (hdb p σ).1 (hW₀b p σ).1,
      (mul_le_of_le_one_right (hdb p σ).1 (hW₀b p σ).2).trans (hdb p σ).2⟩).integrable one_le_two
  have hWa := (r.mesh (j p)).integrable_comp_of_integrable
    ((mem_unit (hWm p) (hWb p)).integrable one_le_two)
  have hW₀a := (r.mesh (j p)).integrable_comp_of_integrable
    ((mem_unit (hW₀m p) (hW₀b p)).integrable one_le_two)
  have hwa := r.field.integrable_comp_of_integrable (MemLp.integrable one_le_two (Lp.memLp w))
  have hva := r.field.integrable_comp_of_integrable (hvLp.integrable one_le_two)
  have hv₀a := r.field.integrable_comp_of_integrable
    ((mem_unit (measurable_clip.comp hvm') fun φ => ⟨clip_nonneg (v φ),clip_le_one (v φ)⟩).integrable
      one_le_two)
  have hdiff (x : Ξ) : |A (π (j p) x) - A₀ (π (j p) x)| ≤
      |W p (π (j p) x) - w (g x)| + |w (g x) - v (g x)| +
        |W₀ p (π (j p) x) - Recovery.Relay.Label.clip (v (g x))| := by
    let σ := π (j p) x
    have h₀ := abs_sub_le (W p σ) (Recovery.Relay.Label.clip (v (g x))) (W₀ p σ)
    have h₁ := abs_sub_clip_le (hWb p σ) (v (g x))
    have h₂ := abs_sub_le (W p σ) (w (g x)) (v (g x))
    have h₃ := abs_sub_comm (Recovery.Relay.Label.clip (v (g x))) (W₀ p σ)
    change |d p σ * W p σ - d p σ * W₀ p σ| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hdb p σ).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hdb p σ).2).trans ?_
    change |W p σ - W₀ p σ| ≤ |W p σ - w (g x)| + |w (g x) - v (g x)| +
      |W₀ p σ - Recovery.Relay.Label.clip (v (g x))|
    linarith only [h₀,h₁,h₂,h₃]
  have herr := integral_mono
    (((r.mesh (j p)).integrable_comp_of_integrable hAi).sub
      ((r.mesh (j p)).integrable_comp_of_integrable hA₀i)).abs
    (((hWa.sub hwa).abs.add (hwa.sub hva).abs).add (hW₀a.sub hv₀a).abs) hdiff
  rw [integral_add' ((hWa.sub hwa).abs.add (hwa.sub hva).abs) (hW₀a.sub hv₀a).abs,
    integral_add' (hWa.sub hwa).abs (hwa.sub hva).abs] at herr
  simp only [Pi.sub_apply,Function.comp_apply] at herr
  let E := (XY.freeState (β (j p))).toMeasure[A | D (j p)]
  let E₀ := (XY.freeState (β (j p))).toMeasure[A₀ | D (j p)]
  have hE : (∫ x, |E (π (j p) x) - E₀ (π (j p) x)| ∂ρ) ≤ ε / 2 := by
    refine (projected_mean_error (D := D (j p)) (r.mesh (j p)) hAi hA₀i).trans ?_
    change (∫ x, |W₀ p (π (j p) x) - Recovery.Relay.Label.clip (v (g x))| ∂ρ) < η at hp₁
    dsimp [η] at hp₀ hp₁ hstat
    linarith only [herr,hp₀,hp₁,hstat]
  have hEi : Integrable (E ∘ π (j p)) ρ :=
    (r.mesh (j p)).integrable_comp_of_integrable integrable_condExp
  have hE₀i : Integrable (E₀ ∘ π (j p)) ρ :=
    (r.mesh (j p)).integrable_comp_of_integrable integrable_condExp
  have hFi : Integrable (F ∘ g) ρ := r.field.integrable_comp_of_integrable
    ((mem_unit (hFm.mono hD.limit le_rfl) hFb).integrable one_le_two)
  change (∫ x, |E (π (j p) x) - F (g x)| ∂ρ) ≤ ε
  change (∫ x, |E₀ (π (j p) x) - F (g x)| ∂ρ) ≤ ε / 2 at hpF
  exact (mean_abs_triangle hEi hE₀i hFi).trans ((add_le_add hE hpF).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
