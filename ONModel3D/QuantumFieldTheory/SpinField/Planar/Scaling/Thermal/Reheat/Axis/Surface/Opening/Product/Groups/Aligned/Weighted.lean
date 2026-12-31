module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Aligned.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Aligned.Weighted.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Weighted.Mean
import Mathlib.Tactic.Linarith

/-! A joint magnetic weight can vary along the full lattice ultrafilter index.
A finite family of local predictors still gives the desired conditional approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set Bornology UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Strong.Mesh (field)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one measurable_clip condExp_unit)
open Equator.Contact.Outer.Redraw (flag)
open scoped Topology

/-- A jointly observable magnetic weight yields a bounded predictor on the projected
exterior record for every required mean absolute error tolerance. -/
theorem aligned_prediction_weighted {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {U V : Set ℂ} (hoU : IsOpen U) (hbU : IsBounded U) (hoV : IsOpen V) (hbV : IsBounded V)
    (hUV : Disjoint (closure U) (closure V))
    {ℱ : Ultrafilter ι} {j : ι → ℕ} {d W : ι → Config → ℝ} {D : ℕ → MeasurableSpace Config}
    (hd : ∀ p, Measurable[sampledInformation (a (j p)) U] (d p))
    (hdb : ∀ p x, 0 ≤ d p x ∧ d p x ≤ 1) (hWm : ∀ p, Measurable (W p))
    (hWb : ∀ p x, 0 ≤ W p x ∧ W p x ≤ 1)
    (happrox : ∃ w : Field 2 → ℝ, Measurable[rectangleRecord μ U ⊔ rectangleRecord μ V] w ∧
      (∀ φ, 0 ≤ w φ ∧ w φ ≤ 1) ∧
      Tendsto (fun p => ∫ x, |W p (π (j p) x) - w (g x)| ∂ρ) ℱ (𝓝 0))
    (hDV : ∀ n, D n ≤ sampledInformation (a n) V)
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ β μ π g D J)
    (hℱ : Tendsto j ℱ atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Field 2 → ℝ, Measurable[J] F ∧ (∀ φ, 0 ≤ F φ ∧ F φ ≤ 1) ∧
      ∀ᶠ p in ℱ, (∫ x, |((XY.freeState (β (j p))).toMeasure[fun σ => d p σ * W p σ | D (j p)]) (π (j p) x) -
        F (g x)| ∂ρ) ≤ ε := by
  classical
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  obtain ⟨w,hwm,hwb,hWlim⟩ := happrox
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨k,A,B,b,hA,hB,hb,hBb,hSq,hBlim⟩ := rectangleRecord_split r hi hoU hoV hwm hwb hη
  let ζ := (ε / 2) / ((k : ℝ) + 1)
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hζ : 0 < ζ := div_pos (half_pos hε) hden
  let d₀ (i : Fin k) (p : ι) (σ : Config) := d p σ * flag i (A (j p) σ)
  have hd₀ (i : Fin k) (p : ι) : Measurable[sampledInformation (a (j p)) U] (d₀ i p) :=
    (hd p).mul (Measurable.ite (hA (j p) i) measurable_const measurable_const)
  have hd₀b (i : Fin k) (p : ι) (σ : Config) : 0 ≤ d₀ i p σ ∧ d₀ i p σ ≤ 1 := by
    unfold d₀ flag
    split_ifs <;> simp [hdb p σ]
  choose f hf hfb hfe using fun i => aligned_prediction r hS hR ht he hi
    hoU hbU hoV hbV hUV (hd₀ i) (hB i) (hd₀b i) (hBb i) (hb i) (hSq i) hDV hD hℱ hζ
  let G (φ : Field 2) := ∑ i, f i φ
  let F := Recovery.Relay.Label.clip ∘ G
  have hG : Measurable[J] G := by
    let _ : MeasurableSpace (Field 2) := J
    exact Finset.measurable_fun_sum _ fun i _ => hf i
  refine ⟨F,measurable_clip.comp hG,fun φ => ⟨clip_nonneg _,clip_le_one _⟩,?_⟩
  filter_upwards [hWlim.eventually_lt_const hη,hℱ.eventually hBlim,eventually_all.mpr hfe] with
    p hWp hBp hp
  let X (σ : Config) := d p σ * W p σ
  let Y (σ : Config) := d p σ * B (A (j p) σ) (j p) σ
  let Q (i : Fin k) (σ : Config) := d₀ i p σ * B i (j p) σ
  have hXm : Measurable X := ((hd p).mono (Recovery.Cell.information_le _) le_rfl).mul (hWm p)
  have hXb (σ : Config) : 0 ≤ X σ ∧ X σ ≤ 1 :=
    ⟨mul_nonneg (hdb p σ).1 (hWb p σ).1,
      (mul_le_of_le_one_right (hdb p σ).1 (hWb p σ).2).trans (hdb p σ).2⟩
  have hXi : Integrable X (XY.freeState (β (j p))).toMeasure := (mem_unit hXm hXb).integrable one_le_two
  have hQi (i : Fin k) : Integrable (Q i) (XY.freeState (β (j p))).toMeasure := by
    have hm : Measurable (Q i) := ((hd₀ i p).mono (Recovery.Cell.information_le _) le_rfl).mul
      ((hB i (j p)).mono (Recovery.Cell.information_le _) le_rfl)
    exact (mem_unit hm fun σ => ⟨mul_nonneg (hd₀b i p σ).1 (hBb i (j p) σ).1,
      (mul_le_of_le_one_right (hd₀b i p σ).1 (hBb i (j p) σ).2).trans
        (hd₀b i p σ).2⟩).integrable one_le_two
  have hYeq : (fun σ => ∑ i, Q i σ) = Y := by
    funext σ
    rw [Finset.sum_eq_single (A (j p) σ)]
    · simp [Q,Y,d₀,flag]
    · intro i _ hi'
      simp [Q,d₀,flag,Ne.symm hi']
    · simp
  have hYi : Integrable Y (XY.freeState (β (j p))).toMeasure := hYeq ▸ integrable_finsetSum _ (fun i _ => hQi i)
  have hWi : Integrable (W p) (XY.freeState (β (j p))).toMeasure := (mem_unit (hWm p) (hWb p)).integrable one_le_two
  have hwi : Integrable w μ.toMeasure :=
    (mem_unit (hwm.mono (sup_le (rectangleRecord_le μ U) (rectangleRecord_le μ V)) le_rfl)
      hwb).integrable one_le_two
  have hBi : Integrable (fun x => B (A (j p) (π (j p) x)) (j p) (π (j p) x)) ρ := by
    have heval : (fun σ => B (A (j p) σ) (j p) σ) =
        fun σ => ∑ i, flag i (A (j p) σ) * B i (j p) σ := by
      funext σ
      rw [Finset.sum_eq_single (A (j p) σ)]
      · simp [flag]
      · intro i _ hi'
        simp [flag,Ne.symm hi']
      · simp
    have hBν : Integrable (fun σ => B (A (j p) σ) (j p) σ) (XY.freeState (β (j p))).toMeasure := by
      rw [heval]
      refine integrable_finsetSum _ fun i _ => ?_
      have hm : Measurable (fun σ => flag i (A (j p) σ) * B i (j p) σ) :=
        (Measurable.ite (Recovery.Cell.information_le _ _ (hA (j p) i)) measurable_const
          measurable_const).mul ((hB i (j p)).mono (Recovery.Cell.information_le _) le_rfl)
      exact (mem_unit hm fun σ => by unfold flag; split_ifs <;> simp [hBb i (j p) σ]).integrable one_le_two
    exact (r.mesh (j p)).integrable_comp_of_integrable hBν
  have hAerr : (∫ x, |X (π (j p) x) - Y (π (j p) x)| ∂ρ) ≤ ε / 2 := by
    have h₁ := (r.mesh (j p)).integrable_comp_of_integrable hWi
    have h₂ := r.field.integrable_comp_of_integrable hwi
    have hpt (x : Ξ) : |X (π (j p) x) - Y (π (j p) x)| ≤
        |W p (π (j p) x) - w (g x)| + |B (A (j p) (π (j p) x)) (j p) (π (j p) x) - w (g x)| := by
      unfold X Y
      rw [← mul_sub,abs_mul,abs_of_nonneg (hdb p _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hdb p _).2).trans
        ((abs_sub_le _ (w (g x)) _).trans (add_le_add le_rfl (abs_sub_comm _ _).le))
    have h := integral_mono
      (((r.mesh (j p)).integrable_comp_of_integrable hXi).sub
        ((r.mesh (j p)).integrable_comp_of_integrable hYi)).abs
      ((h₁.sub h₂).abs.add (hBi.sub h₂).abs) hpt
    rw [integral_add' (h₁.sub h₂).abs (hBi.sub h₂).abs] at h
    simp only [Pi.sub_apply,Function.comp_apply] at h
    dsimp [η] at hWp hBp
    linarith only [h,hWp,hBp]
  let E₀ := (XY.freeState (β (j p))).toMeasure[X | D (j p)]
  let E₁ := (XY.freeState (β (j p))).toMeasure[Y | D (j p)]
  have hE : (∫ x, |E₀ (π (j p) x) - E₁ (π (j p) x)| ∂ρ) ≤ ε / 2 :=
    (projected_mean_error (D := D (j p)) (r.mesh (j p)) hXi hYi).trans hAerr
  have hfI (i : Fin k) : Integrable (f i ∘ g) ρ := r.field.integrable_comp_of_integrable
    ((mem_unit ((hf i).mono hD.limit le_rfl) (hfb i)).integrable one_le_two)
  have hSum : (∫ x, |E₁ (π (j p) x) - G (g x)| ∂ρ) ≤ ε / 2 := by
    have h := projected_sum_error (D := D (j p)) (r.mesh (j p)) hQi hfI
    rw [hYeq] at h
    refine h.trans ((Finset.sum_le_sum fun i _ => hp i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (le_of_lt hζ)).trans_eq
      (mul_div_cancel₀ _ hden.ne')
  have hI₀ : Integrable (E₀ ∘ π (j p)) ρ :=
    (r.mesh (j p)).integrable_comp_of_integrable integrable_condExp
  have hI₁ : Integrable (E₁ ∘ π (j p)) ρ :=
    (r.mesh (j p)).integrable_comp_of_integrable integrable_condExp
  have hIG : Integrable (G ∘ g) ρ := integrable_finsetSum _ fun i _ => hfI i
  have hIF : Integrable (F ∘ g) ρ :=
    (mem_unit ((measurable_clip.comp (hG.mono hD.limit le_rfl)).comp r.field.measurable)
      fun x => ⟨clip_nonneg _,clip_le_one _⟩).integrable one_le_two
  have hunit := (r.mesh (j p)).quasiMeasurePreserving.ae (condExp_unit (μ := (XY.freeState (β (j p))).toMeasure) (L := D (j p)) (hD.le _) hXm hXb)
  have hclip := integral_mono_ae (hI₀.sub hIF).abs (hI₀.sub hIG).abs
    (hunit.mono fun x hx => abs_sub_clip_le hx (G (g x)))
  have htriangle := mean_abs_triangle hI₀ hI₁ hIG
  change (∫ x, |E₀ (π (j p) x) - F (g x)| ∂ρ) ≤ ε
  simp only [Pi.sub_apply,Function.comp_apply] at hclip htriangle
  linarith only [hclip,htriangle,hE,hSum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
