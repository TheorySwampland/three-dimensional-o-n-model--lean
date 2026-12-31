module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Aligned.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Prediction.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Prediction.Square
import Mathlib.Tactic.Linarith

/-! Projection to an exterior record transports the bounded finite-label predictor.
The inner lattice tests can depend on an arbitrary index mapped to the lattice scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set Bornology UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer
open Recovery.Relay.Label (clip clip_eq clip_nonneg clip_le_one measurable_clip condExp_unit)
open scoped Topology

/-- Strong exterior tests have arbitrarily accurate magnetic predictors after conditioning.
The inner tests may depend on the full refining ultrafilter index. -/
theorem aligned_prediction {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {U V : Set ℂ} (hoU : IsOpen U) (hbU : IsBounded U) (hoV : IsOpen V) (hbV : IsBounded V)
    (hUV : Disjoint (closure U) (closure V))
    {ℱ : Ultrafilter ι} {j : ι → ℕ} {d : ι → Config → ℝ} {W : ℕ → Config → ℝ}
    {w : Field 2 → ℝ} {D : ℕ → MeasurableSpace Config}
    (hd : ∀ p, Measurable[sampledInformation (a (j p)) U] (d p))
    (hw : ∀ n, Measurable[sampledInformation (a n) V] (W n))
    (hdb : ∀ p x, 0 ≤ d p x ∧ d p x ≤ 1) (hwb : ∀ n x, 0 ≤ W n x ∧ W n x ≤ 1)
    (hwm : Measurable w) (hW : Square ρ (fun n => W n ∘ π n) (w ∘ g))
    (hDV : ∀ n, D n ≤ sampledInformation (a n) V)
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ β μ π g D J)
    (hℱ : Tendsto j ℱ atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Field 2 → ℝ, Measurable[J] F ∧ (∀ φ, 0 ≤ F φ ∧ F φ ≤ 1) ∧
      ∀ᶠ p in ℱ, (∫ x, |((XY.freeState (β (j p))).toMeasure[fun σ => d p σ * W (j p) σ | D (j p)]) (π (j p) x) -
        F (g x)| ∂ρ) ≤ ε := by
  classical
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  let η := ε / 30
  let ξ := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨P,_,_,_,_,k,L,f,hL,hf,hSq,hcorr⟩ :=
    aligned_decorrelation r hS hR ht he hi hoU hbU hoV hbV hUV hη
  let Good (p : ι) (b : Fin k → ℝ) : Prop :=
    (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧
      ∀ v : Config → ℝ, Measurable[sampledInformation (a (j p)) V] v →
        (∀ᵐ x ∂(XY.freeState (β (j p))).toMeasure, |v x| ≤ 1) →
        |∫ x, (d p x - b (f (j p) x)) * v x ∂(XY.freeState (β (j p))).toMeasure| ≤ 10*η
  have hGood : ∀ᶠ p in ℱ, ∃ b, Good p b :=
    (hℱ.eventually hcorr).mono fun p hp => hp (d p) (hd p) (hdb p)
  let C (p : ι) : Fin k → ℝ := if hp : ∃ b, Good p b then Classical.choose hp else 0
  have hC (p : ι) (i : Fin k) : 0 ≤ C p i ∧ C p i ≤ 1 := by
    unfold C
    split_ifs with hp
    · exact (Classical.choose_spec hp).1 i
    · simp
  have hCG : ∀ᶠ p in ℱ, Good p (C p) := hGood.mono fun p hp => by
    simpa only [C,dite_eq_left hp] using Classical.choose_spec hp
  have hIc : IsCompact {b : Fin k → ℝ | ∀ i, b i ∈ Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨c,hc,hClim⟩ := hIc.ultrafilter_le_nhds' (ℱ.map C)
    (show {b : Fin k → ℝ | ∀ i, b i ∈ Icc (0 : ℝ) 1} ∈ ↑(ℱ.map C) from
      (show ∀ᶠ p in ℱ, ∀ i, C p i ∈ Icc (0 : ℝ) 1 from .of_forall hC))
  have hCc : ∀ᶠ p in ℱ, ∀ i, |C p i - c i| < ξ := eventually_all.mpr fun i => by
    have hlimc : Tendsto (fun p => C p i) ℱ (𝓝 (c i)) :=
      tendsto_pi_nhds.mp (show Tendsto C ℱ (𝓝 c) from hClim) i
    have h := (hlimc.sub_const (c i)).abs
    rw [sub_self,abs_zero] at h
    exact h.eventually_lt_const hξ
  let w' := Recovery.Relay.Label.clip ∘ w
  have hw'm : Measurable w' := measurable_clip.comp hwm
  have hw'b (φ : Field 2) : 0 ≤ w' φ ∧ w' φ ≤ 1 := ⟨clip_nonneg _,clip_le_one _⟩
  have hW' : Square ρ (fun n => W n ∘ π n) (w' ∘ g) :=
    square_clip_limit hW (hwm.comp r.field.measurable) (fun n x => hwb n (π n x))
  have hfM (n : ℕ) : Measurable (f n) := (hf n).mono (Recovery.Cell.information_le _) le_rfl
  have hWM (n : ℕ) : Measurable (W n) := (hw n).mono (Recovery.Cell.information_le _) le_rfl
  let B (n : ℕ) (σ : Config) := c (f n σ) * W n σ
  let b (φ : Field 2) := c (L φ) * w' φ
  have hBm (n : ℕ) : Measurable (B n) :=
    ((measurable_of_countable c).comp (hfM n)).mul (hWM n)
  have hbm : Measurable b := ((measurable_of_countable c).comp hL).mul hw'm
  have hBb (n : ℕ) (σ : Config) : 0 ≤ B n σ ∧ B n σ ≤ 1 :=
    ⟨mul_nonneg (hc (f n σ)).1 (hwb n σ).1,
      (mul_le_of_le_one_right (hc (f n σ)).1 (hwb n σ).2).trans (hc (f n σ)).2⟩
  have hbb (φ : Field 2) : 0 ≤ b φ ∧ b φ ≤ 1 :=
    ⟨mul_nonneg (hc (L φ)).1 (hw'b φ).1,
      (mul_le_of_le_one_right (hc (L φ)).1 (hw'b φ).2).trans (hc (L φ)).2⟩
  have hEval := square_eval (hL.comp r.field.measurable)
    (fun n => (hfM n).comp (r.mesh n).measurable) hSq (c := c) hc
  have hProd : Square ρ (fun n => B n ∘ π n) (b ∘ g) :=
    square_unit_mul hEval hW' (((measurable_of_countable c).comp hL).comp r.field.measurable)
      (fun n => ((measurable_of_countable c).comp (hfM n)).comp (r.mesh n).measurable)
      (hw'm.comp r.field.measurable) (fun n => (hWM n).comp (r.mesh n).measurable)
      (fun x => hc (L (g x))) (fun n x => hc (f n (π n x)))
      (fun x => hw'b (g x)) (fun n x => hwb n (π n x))
  let f₀ := μ.toMeasure[b | J]
  let F := Recovery.Relay.Label.clip ∘ f₀
  have hP := hD.project (mem_unit hbm hbb) (fun n => mem_unit (hBm n) (hBb n)) hProd
  have hclip : F ∘ g =ᵐ[ρ] f₀ ∘ g :=
    r.field.quasiMeasurePreserving.ae_eq_comp
      ((condExp_unit (μ := μ.toMeasure) hD.limit hbm hbb).mono fun φ hφ => clip_eq hφ.1 hφ.2)
  refine ⟨F,measurable_clip.comp stronglyMeasurable_condExp.measurable,
    fun φ => ⟨clip_nonneg _,clip_le_one _⟩,?_⟩
  have hproj := hℱ.eventually (hP.vanishes.2.eventually_lt_const hξ)
  filter_upwards [hCG,hCc,hproj] with p hp hcp hpr
  let A (σ : Config) := d p σ * W (j p) σ
  let M (σ : Config) := C p (f (j p) σ) * W (j p) σ
  have hAm : Measurable A := ((hd p).mono (Recovery.Cell.information_le _) le_rfl).mul (hWM (j p))
  have hMm : Measurable M := ((measurable_of_countable (C p)).comp (hfM (j p))).mul (hWM (j p))
  have hAi : Integrable A (XY.freeState (β (j p))).toMeasure :=
    (mem_unit hAm fun σ => ⟨mul_nonneg (hdb p σ).1 (hwb (j p) σ).1,
      (mul_le_of_le_one_right (hdb p σ).1 (hwb (j p) σ).2).trans (hdb p σ).2⟩).integrable one_le_two
  have hMi : Integrable M (XY.freeState (β (j p))).toMeasure :=
    (mem_unit hMm fun σ => ⟨mul_nonneg (hC p (f (j p) σ)).1 (hwb (j p) σ).1,
      (mul_le_of_le_one_right (hC p (f (j p) σ)).1 (hwb (j p) σ).2).trans
        (hC p (f (j p) σ)).2⟩).integrable one_le_two
  have hv₁ : (∫ σ, |((XY.freeState (β (j p))).toMeasure[A | D (j p)]) σ - ((XY.freeState (β (j p))).toMeasure[M | D (j p)]) σ| ∂(XY.freeState (β (j p))).toMeasure)
      ≤ 10*η := by
    refine conditional_test_error (hDV (j p)) (Recovery.Cell.information_le _) hAi hMi ?_
    intro v hvm hvb
    have h := hp.2 _ ((hw (j p)).mul hvm) (hvb.mono fun σ hvσ => by
      rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hwb (j p) σ).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hwb (j p) σ).2).trans hvσ)
    simpa only [A,M,Pi.mul_apply,sub_mul,mul_assoc] using h
  have hv₂ : (∫ σ, |((XY.freeState (β (j p))).toMeasure[M | D (j p)]) σ -
      ((XY.freeState (β (j p))).toMeasure[B (j p) | D (j p)]) σ| ∂(XY.freeState (β (j p))).toMeasure) ≤ ξ := by
    refine conditional_uniform_error hMi ((mem_unit (hBm _) (hBb _)).integrable one_le_two) fun σ => ?_
    change |C p (f (j p) σ) * W (j p) σ - c (f (j p) σ) * W (j p) σ| ≤ ξ
    rw [← sub_mul,abs_mul,abs_of_nonneg (hwb (j p) σ).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hwb (j p) σ).2).trans (hcp _).le
  let E₀ := (XY.freeState (β (j p))).toMeasure[A | D (j p)]
  let E₁ := (XY.freeState (β (j p))).toMeasure[M | D (j p)]
  let E₂ := (XY.freeState (β (j p))).toMeasure[B (j p) | D (j p)]
  have hmap (A₀ A₁ : Config → ℝ) (h₀ : Measurable A₀) (h₁ : Measurable A₁) :
      (∫ x, |A₀ (π (j p) x) - A₁ (π (j p) x)| ∂ρ) =
      ∫ σ, |A₀ σ - A₁ σ| ∂(XY.freeState (β (j p))).toMeasure := by
    rw [← (r.mesh (j p)).map_eq]
    exact (integral_map (r.mesh (j p)).measurable.aemeasurable
      (f := fun σ => |A₀ σ - A₁ σ|) (h₀.sub h₁).abs.aestronglyMeasurable).symm
  have hme {u : Config → ℝ} : Measurable ((XY.freeState (β (j p))).toMeasure[u | D (j p)]) :=
    stronglyMeasurable_condExp.measurable.mono (hD.le _) le_rfl
  have hv₁' : (∫ x, |E₀ (π (j p) x) - E₁ (π (j p) x)| ∂ρ) ≤ 10*η :=
    (hmap E₀ E₁ hme hme).trans_le hv₁
  have hv₂' : (∫ x, |E₁ (π (j p) x) - E₂ (π (j p) x)| ∂ρ) ≤ ξ :=
    (hmap E₁ E₂ hme hme).trans_le hv₂
  have hiE {u : Config → ℝ} : Integrable ((XY.freeState (β (j p))).toMeasure[u | D (j p)] ∘ π (j p)) ρ :=
    (r.mesh _).integrable_comp_of_integrable integrable_condExp
  have hI₀ : Integrable (E₀ ∘ π (j p)) ρ := hiE
  have hI₁ : Integrable (E₁ ∘ π (j p)) ρ := hiE
  have hI₂ : Integrable (E₂ ∘ π (j p)) ρ := hiE
  have hIf : Integrable (f₀ ∘ g) ρ := r.field.integrable_comp_of_integrable integrable_condExp
  have htriangle := integral_mono (hI₀.sub hIf).abs
    (((hI₀.sub hI₁).abs.add (hI₁.sub hI₂).abs).add (hI₂.sub hIf).abs) fun x =>
      (abs_sub_le (E₀ (π (j p) x)) (E₂ (π (j p) x)) (f₀ (g x))).trans
        (add_le_add (abs_sub_le _ (E₁ (π (j p) x)) _) le_rfl)
  rw [integral_add' ((hI₀.sub hI₁).abs.add (hI₁.sub hI₂).abs) (hI₂.sub hIf).abs,
    integral_add' (hI₀.sub hI₁).abs (hI₁.sub hI₂).abs] at htriangle
  have heq : (∫ x, |E₀ (π (j p) x) - F (g x)| ∂ρ) =
      ∫ x, |E₀ (π (j p) x) - f₀ (g x)| ∂ρ :=
    integral_congr_ae (hclip.mono fun x hx => by
      change F (g x) = f₀ (g x) at hx
      exact congrArg (fun y => |E₀ (π (j p) x) - y|) hx)
  change (∫ x, |E₀ (π (j p) x) - F (g x)| ∂ρ) ≤ ε
  rw [heq]
  change (∫ x, |E₂ (π (j p) x) - f₀ (g x)| ∂ρ) < ξ at hpr
  simp only [Pi.sub_apply,Function.comp_apply] at htriangle
  dsimp [η,ξ] at hv₁' hv₂' hpr
  linarith only [htriangle,hv₁',hv₂',hpr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
