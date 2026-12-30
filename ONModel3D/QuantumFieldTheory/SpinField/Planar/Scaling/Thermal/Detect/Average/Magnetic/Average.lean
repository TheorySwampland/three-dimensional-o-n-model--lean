module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
import Mathlib.Tactic.Linarith

/-! Conditional information as an average of log likelihood ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {B : Finset Tag} {P D A : Finset Entry}

variable (β) in
def conditional (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (p : Sample) :=
  likelihood β ν X U (D ∪ A) p / likelihood β ν X U D p

theorem likelihood_pos (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (F : Finset Entry) (p : Sample) : 0 < likelihood β ν X U F p :=
  density_pos ..

theorem conditional_pos (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (p : Sample) : 0 < conditional β ν X U D A p :=
  div_pos (likelihood_pos ..) (likelihood_pos ..)

theorem log_conditional (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (p : Sample) :
    Real.log (conditional β ν X U D A p) =
      score β ν X U (D ∪ A) p - score β ν X U D p :=
  Real.log_div (likelihood_pos ..).ne' (likelihood_pos ..).ne'

theorem conditional_integrable (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D A : Finset Entry) (B : Finset Tag) :
    Integrable (fun p => Real.log (conditional β ν X U D A p)) (Magnetic.law ν X B) := by
  simp only [log_conditional]
  exact (score_integrable ..).sub (score_integrable ..)

private theorem charge_identity (ν : Channel.State) (X : ℝ) (h : Disjoint P A) (D : Finset Entry) :
    (∑ i ∈ P ∪ D, charge ν X i) + (∑ i ∈ D ∪ A, charge ν X i) =
      (∑ i ∈ P ∪ D ∪ A, charge ν X i) + ∑ i ∈ D, charge ν X i := by
  have hi : (P ∪ D) ∩ (D ∪ A) = D := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨hp,ha⟩ => hp.elim (fun h₁ => ha.resolve_right
      (disjoint_left.mp h h₁)) id, fun hd => ⟨.inr hd,.inl hd⟩⟩
  have hu : P ∪ D ∪ (D ∪ A) = P ∪ D ∪ A := by simp [union_assoc]
  have hm := sum_union_inter (s₁ := P ∪ D) (s₂ := D ∪ A) (f := charge ν X)
  rw [hi,hu] at hm
  exact hm.symm

theorem cmi_log (X : ℝ) (hν : ResamplesWindow β U ν)
    (hp : Inside U P) (hd : Inside U D) (ha : Inside U A)
    (h : Disjoint P A) (hb : (P ∪ D ∪ A).toRight ⊆ B) :
    cmi (H ν X) P D A = ∫ p,
      Real.log (conditional β ν X U (P ∪ D) A p / conditional β ν X U D A p) ∂Magnetic.law ν X B := by
  have h₁ : P ∪ D ⊆ P ∪ D ∪ A := subset_union_left
  have h₂ : D ∪ A ⊆ P ∪ D ∪ A := union_subset_union subset_union_right (Subset.refl _)
  have h₃ : D ⊆ P ∪ D ∪ A := subset_union_right.trans h₁
  rw [cmi,H_eq X hν (hp.union hd) ((sub_right h₁).trans hb),
    H_eq X hν (hd.union ha) ((sub_right h₂).trans hb), H_eq X hν hd ((sub_right h₃).trans hb),
    H_eq X hν ((hp.union hd).union ha) hb]
  simp only [Real.log_div (conditional_pos ..).ne' (conditional_pos ..).ne', log_conditional]
  have hi := score_integrable (β := β) ν X U
  have hs (F G : Finset Entry) :
      Integrable (fun p => score β ν X U F p - score β ν X U G p) (Magnetic.law ν X B) :=
    (hi F B).sub (hi G B)
  rw [integral_sub (hs _ _) (hs _ _),
    integral_sub (hi _ B) (hi _ B), integral_sub (hi _ B) (hi _ B)]
  linarith only [charge_identity ν X h D]

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {X : ℝ} {U : Finset Site} {F G : Finset Entry}
    {f : Sample → ℝ}

theorem measurable_likelihood (ν : Channel.State) (X : ℝ) (U : Finset Site) (F : Finset Entry) :
    Measurable (likelihood β ν X U F) := measurable_density ..

theorem uses_likelihood (ν : Channel.State) (X : ℝ) (hf : Inside U F) :
    Uses same F (likelihood β ν X U F) := by
  have h := on_iff.mp (density_on (β := β) ν X F.toLeft.toLeft hf.white hf.magnetic)
  rw [decompose] at h
  exact h

theorem integrable_iff (hν : ResamplesWindow β U ν) (hF : Inside U F)
    (hf : Measurable f) (hu : Uses same F f) :
    Integrable f (Magnetic.law ν X F.toRight) ↔
      Integrable (fun p => f p * likelihood β ν X U F p) base := by
  have ht : On F.toLeft.toLeft F.toLeft.toRight F.toRight f := by
    rw [on_iff,decompose]
    exact hu
  have he := observed_map X hν hF.truth hF.white hF.magnetic (Subset.refl _) hf ht
  have hi (μ : Measure Sample) : Integrable f μ ↔ Integrable id (μ.map f) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).symm
  rw [hi,he,← hi,integrable_withDensity_iff_integrable_smul'
    (measurable_density ..).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [likelihood,ENNReal.toReal_ofReal (density_pos ..).le,smul_eq_mul,mul_comm]

theorem integral_weight (hν : ResamplesWindow β U ν) (hF : Inside U F)
    (hf : Measurable f) (hu : Uses same F f) :
    (∫ p, f p ∂Magnetic.law ν X F.toRight) = ∫ p, f p * likelihood β ν X U F p ∂base := by
  rw [(score_density X hν hF (Subset.refl _)).formula _ hf hu]
  simp only [score,Real.exp_log (likelihood_pos ..)]

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {r : Sample × Ω → Sample}

theorem average (hν : ResamplesWindow β U ν) (hF : Inside U F) (hG : Inside U G)
    (hr : MeasurePreserving r (base.prod ρ) base) (he : Refines F G r)
    (hf : Measurable f) (hu : Uses same G f) (hi : Integrable f (Magnetic.law ν X G.toRight)) :
    let g := fun p => ∫ y, f (r (p,y)) *
      (likelihood β ν X U G (r (p,y)) / likelihood β ν X U F p) ∂ρ
    Integrable g (Magnetic.law ν X F.toRight) ∧
      (∫ p, g p ∂Magnetic.law ν X F.toRight) = ∫ p, f p ∂Magnetic.law ν X G.toRight := by
  intro g
  let k := fun p => f p * likelihood β ν X U G p
  let t := fun p => ∫ y, k (r (p,y)) ∂ρ
  have hk : Measurable k := hf.mul (measurable_likelihood ..)
  have ht : Measurable t :=
    (hk.comp hr.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hu' : Uses same F t := by
    intro p q h
    exact integral_congr_ae (ae_of_all _ fun y => congrArg₂ (· * ·)
      (hu _ _ (he p q h y)) (uses_likelihood ν X hG _ _ (he p q h y)))
  have hi' : Integrable (fun z => k (r z)) (base.prod ρ) :=
    hr.integrable_comp_of_integrable ((integrable_iff hν hG hf hu).mp hi)
  have eq (p : Sample) : g p = t p / likelihood β ν X U F p := by
    simp only [g,t,k,← mul_div_assoc,integral_div]
  have hm : Measurable g := (funext eq).symm ▸ ht.div (measurable_likelihood ..)
  have hd : Uses same F g := fun p q hh => by
    rw [eq,eq,hu' p q hh,uses_likelihood ν X hF p q hh]
  have hmul (p) : g p * likelihood β ν X U F p = t p := by
    rw [eq,div_mul_cancel₀ _ (likelihood_pos ..).ne']
  rw [integrable_iff hν hF hm hd,integral_weight hν hF hm hd,integral_weight hν hG hf hu]
  simp only [hmul]
  refine ⟨hi'.integral_prod_left,?_⟩
  have hchange : (∫ p, k p ∂base) = ∫ z, k (r z) ∂base.prod ρ := by
    conv_lhs => rw [← hr.map_eq]
    exact integral_map hr.measurable.aemeasurable hk.aestronglyMeasurable
  exact (integral_prod _ hi').symm.trans hchange.symm

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
