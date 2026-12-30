module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split

/-! Likelihood ratios for new observations and the posterior state kernel. -/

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

variable (ν : Channel.State) (X : ℝ) {U J Q : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem likelihood_labels (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) :
    likelihood β ν X U (labels (White.labels J D) A) p = density β ν X U J D A p := by
  have h₁ : (White.labels J D).toLeft = J := by
    ext i
    simp [White.labels]
  have h₂ : (White.labels J D).toRight = D := by
    ext ⟨i,v⟩
    simp [White.labels,truth]
  rw [likelihood,labels_left,labels_right,h₁,h₂]

theorem ratio_truth (U J Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (p : Sample) (e : Pattern 2 Q) :
    let F := labels (White.labels J D) A
    likelihood β ν X U (F ∪ old (truth Q)) (fill Q (p,e)) / likelihood β ν X U F p =
      nextDensity β ν X U J D A p Q e := by
  intro F
  unfold F
  rw [union_comm,truth_record,likelihood_labels]
  exact congrArg (_ / ·) (likelihood_labels ν X U J D A p)

theorem conditional_fill (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U)
    (hq : Disjoint Q J) (p : Sample) (e : Pattern 2 Q) :
    conditional β ν X U (labels (White.labels J D) A) (old (truth Q)) (fill Q (p,e)) =
      nextDensity β ν X U J D A p Q e := by
  have he := density_on (β := β) ν X J hd ha (fill Q (p,e)) p (fun i hi => by
    simp [fill,White.fill,fillRegion,disjoint_left.mp hq.symm hi]) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [conditional,likelihood_labels,he,← likelihood_labels ν X U J D A p]
  exact ratio_truth ν X U J Q D A p e

theorem ratio_fresh (U J : Finset Site) (D : Finset White.Tag)
    (hn : j ∉ A) (p : Sample) (y : Relay.Bit) :
    let F := labels (White.labels J D) A
    likelihood β ν X U (F ∪ fresh {j}) (replace j (p,y)) / likelihood β ν X U F p =
      Relay.law (prediction β ν X U J D A p j) y := by
  intro F
  have hu : F ∪ fresh {j} = labels (White.labels J D) (insert j A) := by
    unfold F
    rw [labels,labels,union_assoc,← fresh_union,union_comm A,singleton_union]
  unfold F at hu ⊢
  rw [hu,likelihood_labels,likelihood_labels]
  exact predict_replace ν X U J D hn p y

theorem conditional_replace (J : Finset Site) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ k ∈ A, k.2.1 ⊆ U) (hn : j ∉ A) (p : Sample) (y : Relay.Bit) :
    conditional β ν X U (labels (White.labels J D) A) (fresh {j}) (replace j (p,y)) =
      Relay.law (prediction β ν X U J D A p j) y := by
  have he := density_on (β := β) ν X J hd ha (replace j (p,y)) p (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i hi => Function.update_of_ne (show i ≠ j from fun e => hn (e ▸ hi)) _ _)
  rw [conditional,likelihood_labels,he,← likelihood_labels ν X U J D A p]
  exact ratio_fresh ν X U J D hn p y

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {P F E : Finset Entry}

variable (β) in
def logChange (ν : Channel.State) (X : ℝ) (U : Finset Site) (P F E : Finset Entry) (p : Sample) :=
  Real.log (conditional β ν X U (P ∪ F) E p / conditional β ν X U F E p)

theorem change_measurable (ν : Channel.State) (X : ℝ) (U : Finset Site) (P F E : Finset Entry) :
    Measurable (logChange β ν X U P F E) :=
  (((measurable_likelihood ..).div (measurable_likelihood ..)).div
    ((measurable_likelihood ..).div (measurable_likelihood ..))).log

theorem change_integrable (ν : Channel.State) (X : ℝ) (U : Finset Site) (P F E : Finset Entry)
    (A : Finset Tag) : Integrable (logChange β ν X U P F E) (Magnetic.law ν X A) := by
  have he : logChange β ν X U P F E = fun p =>
      Real.log (conditional β ν X U (P ∪ F) E p) - Real.log (conditional β ν X U F E p) :=
    funext fun p => Real.log_div (conditional_pos ..).ne' (conditional_pos ..).ne'
  rw [he]
  exact (conditional_integrable ..).sub (conditional_integrable ..)

theorem change_uses (ν : Channel.State) (X : ℝ) (hp : Inside U P) (hf : Inside U F)
    (he : Inside U E) : Uses same (P ∪ F ∪ E) (logChange β ν X U P F E) := by
  intro p q h
  have h₁ : P ∪ F ⊆ P ∪ F ∪ E := subset_union_left
  have h₂ : F ∪ E ⊆ P ∪ F ∪ E := union_subset_union subset_union_right (Subset.refl _)
  have h₃ : F ⊆ P ∪ F ∪ E := subset_union_right.trans h₁
  unfold logChange conditional
  rw [uses_likelihood ν X ((hp.union hf).union he) _ _ h,
    (uses_likelihood ν X (hp.union hf)).mono h₁ _ _ h,
    (uses_likelihood ν X (hf.union he)).mono h₂ _ _ h,
    (uses_likelihood ν X hf).mono h₃ _ _ h]

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {r : Sample × Ω → Sample}

theorem average_cmi (hν : ResamplesWindow β U ν) (X : ℝ)
    (hp : Inside U P) (hf : Inside U F) (he : Inside U E) (hd : Disjoint P E)
    (hr : MeasurePreserving r (base.prod ρ) base)
    (hj : Refines (P ∪ F) (P ∪ F ∪ E) r) :
    let g := fun p => ∫ y, logChange β ν X U P F E (r (p,y)) *
      (likelihood β ν X U (P ∪ F ∪ E) (r (p,y)) / likelihood β ν X U (P ∪ F) p) ∂ρ
    Integrable g (Magnetic.law ν X (P ∪ F).toRight) ∧
      cmi (H ν X) P F E = ∫ p, g p ∂Magnetic.law ν X (P ∪ F).toRight := by
  intro g
  obtain ⟨hi,hi'⟩ := average hν (hp.union hf) ((hp.union hf).union he) hr hj
    (change_measurable (β := β) ν X U P F E) (change_uses (β := β) ν X hp hf he) (change_integrable ..)
  exact ⟨hi,(cmi_log X hν hp hf he hd (Subset.refl _)).trans hi'.symm⟩

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open ProbabilityTheory

variable (ν : Channel.State) (X : ℝ) (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag)

theorem lintegral_state (p : Sample) {f : Channel.Field → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ σ, f σ ∂(state β ν X U J D A p).toMeasure) =
      ∫⁻ η, ENNReal.ofReal (posterior β ν X U J D A p η) * f (fillRegion (U \ J) p.1.1 η)
        ∂reference 2 (U \ J) := by
  have h : Measurable (posterior β ν X U J D A p) :=
    (continuous_posterior ν X U J D A p).measurable
  rw [state,ProbabilityMeasure.toMeasure_map,lintegral_map hf (continuous_fill _ _).measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ h.ennreal_ofReal
    (hf.comp (continuous_fill _ _).measurable)

theorem state_measurable : Measurable fun p => (state β ν X U J D A p).toMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let f := s.indicator (1 : Channel.Field → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hs
  have hm : Measurable fun p : Sample × Pattern 2 (U \ J) =>
      ENNReal.ofReal (posterior β ν X U J D A p.1 p.2) *
        f (fillRegion (U \ J) p.1.1.1 p.2) :=
    (measurable_posterior ν X U J D A).ennreal_ofReal.mul
      (hf.comp (measurable_fill (U \ J)).fst.fst)
  have he (p : Sample) :
      (state β ν X U J D A p).toMeasure s = ∫⁻ σ, f σ ∂(state β ν X U J D A p).toMeasure :=
    (lintegral_indicator_one hs).symm
  simp only [he,lintegral_state ν X U J D A _ hf]
  exact hm.lintegral_prod_right'

variable (β) in
def stateKernel : Kernel Sample Channel.Field :=
  ⟨fun p => (state β ν X U J D A p).toMeasure, state_measurable ..⟩

instance : IsMarkovKernel (stateKernel β ν X U J D A) :=
  ⟨fun p => (state β ν X U J D A p).property⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
