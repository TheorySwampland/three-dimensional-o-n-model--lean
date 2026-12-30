module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Change.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Passage
import Mathlib.Tactic.Linarith

/-! Compare the information in a full exterior with that of the wall
in a reference box. A single multiplier on the exterior, common to
both marginals, cancels. The comparison still works when the actual
law differs from the first law by an exponential tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Window.Ramp (Channel.State Channel.Field Panel truth truth_union truth_disjoint)
open Equator.Window.Ramp
open Equator.Window.Ramp.White (base same labels H Sample Tag density_control
  integrable_envelope measurable_density law_density spin_law)
open Equator.Window.Ramp.Budget.Centered (logDensity increment labels_subset tag_site)
open Equator.Window.Ramp.Dual (Density)
open Equator.Window.Bridge (tags tags_read cmi_excess excess)
open UniqueCFT.Entropy (cmi)

variable {μ ν ρ : Channel.State} {X : ℝ} {U I S E P J : Finset Site}
    {Y : Panel} {v : Sample → ℝ}

/-- A log density for one law is integrable in every other experiment
using the same Gaussian noise scale. -/
theorem log_integrable (ρ ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset Tag) :
    Integrable (logDensity ν X U J D) (White.law ρ X) := by
  obtain ⟨K,hK⟩ := density_control ν X U J D
  exact ((integrable_const K).add (integrable_envelope ρ X D)).mono'
    (measurable_density ν X U J D).log.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hK p).2)

theorem increment_integrable (ρ ν : Channel.State) (X : ℝ) (U J P S : Finset Site) (Y : Panel) :
    Integrable (increment ν X U J P S Y) (White.law ρ X) :=
  (((log_integrable ..).add (log_integrable ..)).sub (log_integrable ..)).sub (log_integrable ..)

/-- The law μ has the same interior kernels as ν. The wall S belongs
to the observed exterior E. The multiplier is evaluated on spins. -/
structure Exterior (μ ν : Channel.State) (U I S E : Finset Site) where
  factor : Channel.Field → ℝ
  continuous : Continuous factor
  window : ResamplesWindow betaChi U ν
  inside : I ⊆ U
  formula : ∀ (X : ℝ) (J : Finset Site) (D : Finset Tag), J ⊆ I → (∀ j ∈ D, j.1 ∈ I) →
    Density same base (White.law μ X) (labels (J ∪ E) D)
      (fun p => factor p.1 + logDensity ν X U (J ∪ S) D p)

theorem Exterior.compare (h : Exterior μ ν U I S E) (hq : Reweight (White.law μ X) (White.law ρ X) v)
    (hp : P ⊆ I) (hj : J ⊆ I) (hy : Y.support ⊆ I) (hd : Disjoint P E) :
    cmi (H ρ X) (truth P) (truth J ∪ Y.read) (truth E) ≤
      (∫ p, increment ν X U J P S Y p ∂White.law ρ X) + ∫ p, v p ∂White.law ρ X := by
  let D := tags Y
  have hs := tag_site hy
  have ht := tag_site (hy.trans h.inside)
  have h₁ := h.formula X (J ∪ P) D (union_subset hj hp) hs
  have h₂ := h.formula X J D hj hs
  have h₃ := law_density X h.window ((union_subset hj hp).trans h.inside) ht
  have h₄ := law_density X h.window (hj.trans h.inside) ht
  have hi (A : Finset Site) := log_integrable ρ ν X U A D
  have hf : Integrable (fun p : Sample => h.factor p.1) (White.law ρ X) :=
    (spin_law X ρ).integrable_comp_of_integrable
      (h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hk (A : Finset Site) : Integrable (fun p => h.factor p.1 + logDensity ν X U A D p)
      (White.law ρ X) := hf.add (hi _)
  have ha := hq.difference h₁ h₂ (hk _) (hk _)
    (labels_subset (union_subset_union subset_union_left (Subset.refl _)) (Subset.refl _))
  have hb := conditional h₃ h₄ (hi _) (hi _) (labels_subset subset_union_left (Subset.refl _))
    (hq.bounded h₁ (hk _) (labels_subset subset_union_left (Subset.refl _)))
  rw [integral_add hf (hi _),integral_add hf (hi _)] at ha
  have hl (A : Finset Site) : labels A D = truth A ∪ Y.read := by rw [labels,tags_read]
  have e₁ : truth P ∪ (truth J ∪ Y.read) ∪ truth E = labels (J ∪ P ∪ E) D := by
    rw [hl,truth_union,truth_union]
    ac_rfl
  have e₂ : truth P ∪ (truth J ∪ Y.read) = labels (J ∪ P) D := by
    rw [hl,truth_union]
    ac_rfl
  have e₃ : truth J ∪ Y.read ∪ truth E = labels (J ∪ E) D := by
    rw [hl,truth_union]
    ac_rfl
  rw [cmi_excess _ _ (truth_disjoint hd),excess]
  dsimp only
  rw [e₁,e₂,e₃,← hl J]
  have hsum : Integrable (fun p => logDensity ν X U (J ∪ P ∪ S) D p +
      logDensity ν X U J D p) (White.law ρ X) := (hi _).add (hi _)
  have hsub : Integrable (fun p => logDensity ν X U (J ∪ P ∪ S) D p +
      logDensity ν X U J D p - logDensity ν X U (J ∪ P) D p) (White.law ρ X) := hsum.sub (hi _)
  unfold increment
  dsimp only
  rw [integral_sub hsub (hi _),integral_sub hsum (hi _),integral_add (hi _) (hi _)]
  change _ + ((∫ p, logDensity ν X U (J ∪ P) D p ∂White.law ρ X) -
    ∫ p, logDensity ν X U J D p ∂White.law ρ X) ≤ _ at hb
  linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
