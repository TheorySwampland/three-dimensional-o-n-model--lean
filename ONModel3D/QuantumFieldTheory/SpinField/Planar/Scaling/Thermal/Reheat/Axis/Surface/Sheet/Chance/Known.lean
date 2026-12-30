module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Known
import Mathlib.Tactic.Ring

/-! Decompose the row information density using a white panel and its
exact sites. The negative terms are controlled by their normalized
exponentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory Finset StatisticalMechanics
open Equator Equator.Window
open Equator.Prior.Sheet (blank blank_tags positive_part tag_sites meet four)
open Window.Ramp (Panel truth)
open Window.Bridge (tags tags_read)
open Window.Ramp.White (Sample Tag labels entry)
open Window.Ramp.Budget.Centered (Reading Estimate loss)
open Detect.Window.Ramp.Budget.Centered (logDensity increment reading)

variable {β : ℝ}
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : ℝ} {U K J P T W : Finset Site}
    {D : Finset Tag} {Y : Panel}

/-- Readings of known spins contribute only their own likelihoods. -/
theorem known (hD : ∀ j ∈ D, j.1 ∈ K) (p : Sample) :
    logDensity β ν X U K D p = logDensity β ν X U K ∅ p + ∑ j ∈ D, entry X j p := by
  have h : Detect.Window.Ramp.White.density β ν X U K D p =
      Detect.Window.Ramp.White.density β ν X U K ∅ p * Real.exp (∑ j ∈ D, entry X j p) := by
    unfold Detect.Window.Ramp.White.density
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun η => ?_)
    have he : ∑ j ∈ D, entry X j (Ramp.White.fill (U \ K) (p,η)) = ∑ j ∈ D, entry X j p := by
      refine sum_congr rfl fun j hj => Ramp.White.entry_on (X := X) ?_ rfl
      exact dite_eq_right fun h => (mem_sdiff.mp h).2 (hD j hj)
    simp only [Detect.Window.Ramp.White.weight,he,sum_empty,Real.exp_zero,mul_one]
  unfold logDensity
  rw [h,Real.log_mul (Detect.Window.Ramp.White.density_pos (β := β) ..).ne' (Real.exp_ne_zero _),Real.log_exp]

variable (β) in
/-- Cost of the panel after the far spins are known. -/
def rest (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : ℝ) (U J P T : Finset Site)
    (Y : Panel) : Sample → ℝ :=
  loss (logDensity β ν X U (J ∪ T) (tags Y)) (logDensity β ν X U (J ∪ P ∪ T) ∅)
    (logDensity β ν X U (J ∪ T) ∅) (logDensity β ν X U (J ∪ P ∪ T) (tags Y))

theorem split_increment (hY : Y.support ⊆ W) (p : Sample) :
    increment β ν X U J P T blank p = increment β ν X U J P W blank p +
      -increment β ν X U J P W Y p + increment β ν X U J P T Y p + rest β ν X U J P T Y p := by
  have hs (K : Finset Site) (h : W ⊆ K) : ∀ j ∈ tags Y, j.1 ∈ K := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact h (hY hx)
  have h₁ := known (β := β) (ν := ν) (X := X) (U := U) (hs (J ∪ P ∪ W) subset_union_right) p
  have h₂ := known (β := β) (ν := ν) (X := X) (U := U) (hs (J ∪ W) subset_union_right) p
  unfold increment rest loss
  rw [blank_tags]
  dsimp only
  rw [h₁,h₂]
  ring

private theorem negative_eq (p : Sample) : -increment β ν X U J P W Y p =
    loss (logDensity β ν X U (J ∪ P) (tags Y)) (logDensity β ν X U (J ∪ W) (tags Y))
      (logDensity β ν X U J (tags Y)) (logDensity β ν X U (J ∪ P ∪ W) (tags Y)) p := by
  unfold increment loss
  ring

variable (hν : ResamplesWindow β U ν)

include hν

private theorem cancel (hJ : J ⊆ U) (hP : P ⊆ U) (hW : W ⊆ U) (hy : Y.support ⊆ U) :
    Reading ν X (labels (J ∪ P) (tags Y)) (logDensity β ν X U (J ∪ P) (tags Y)) ∧
    Reading ν X (labels (J ∪ W) (tags Y)) (logDensity β ν X U (J ∪ W) (tags Y)) ∧
    Reading ν X (labels J (tags Y)) (logDensity β ν X U J (tags Y)) ∧
    Reading ν X (labels (J ∪ P ∪ W) (tags Y)) (logDensity β ν X U (J ∪ P ∪ W) (tags Y)) :=
  have hs := tag_sites hy
  ⟨reading X hν (union_subset hJ hP) hs,reading X hν (union_subset hJ hW) hs,reading X hν hJ hs,
    reading X hν (union_subset (union_subset hJ hP) hW) hs⟩

theorem negative (hJ : J ⊆ U) (hP : P ⊆ U) (hW : W ⊆ U) (hy : Y.support ⊆ U)
    (hd : Disjoint P W) : Estimate ν X (fun p => -increment β ν X U J P W Y p) 2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cancel (X := X) hν hJ hP hW hy
  rw [funext (negative_eq (β := β))]
  exact h₁.bound h₂ h₃ h₄ (meet hd) (union_subset
    (Ramp.Budget.Centered.labels_subset subset_union_left (Subset.refl _))
    (Ramp.Budget.Centered.labels_subset (union_subset_union subset_union_left (Subset.refl _))
      (Subset.refl _)))

theorem rest_bound (hJ : J ⊆ U) (hP : P ⊆ U) (hT : T ⊆ U) (hy : Y.support ⊆ U) :
    Estimate ν X (rest β ν X U J P T Y) 2 := by
  have hs := tag_sites hy
  have hjt : J ∪ T ⊆ J ∪ P ∪ T := union_subset_union subset_union_left (Subset.refl _)
  have h₁ := union_subset hJ hT
  have h₂ := union_subset (union_subset hJ hP) hT
  have h₀ : ∀ j ∈ (∅ : Finset Tag), j.1 ∈ U := by simp
  refine (reading X hν h₁ hs).bound (reading X hν h₂ h₀) (reading X hν h₁ h₀)
    (reading X hν h₂ hs) ?_ (union_subset
      (Ramp.Budget.Centered.labels_subset hjt (Subset.refl _))
      (Ramp.Budget.Centered.labels_subset (Subset.refl _) (empty_subset _)))
  rw [inter_comm]
  exact Ramp.Budget.Centered.labels_inter hjt (empty_subset _)

/-- The mean of the density is the information of the table. -/
theorem mean_increment (hJ : J ⊆ U) (hP : P ⊆ U) (hT : T ⊆ U) (hy : Y.support ⊆ U)
    (hd : Disjoint P T) : (∫ p, increment β ν X U J P T Y p ∂Ramp.White.law ν X) =
      UniqueCFT.Entropy.cmi (Ramp.Shell.H ν X U) (truth P) (truth J ∪ Y.read) (truth T) := by
  have hs := tag_sites hy
  have hl (A : Finset Site) : labels A (tags Y) = truth A ∪ Y.read := by rw [labels,tags_read]
  have hc (A : Finset Site) (hA : A ⊆ U) := Detect.Window.Ramp.White.cost_eq X hν hA hs
  have hi (A : Finset Site) : Integrable (logDensity β ν X U A (tags Y)) (Ramp.White.law ν X) :=
    Detect.Window.Ramp.White.log_integrable (β := β) ν X U A (tags Y)
  rw [Ramp.Shell.cmi_eq ν X (by rwa [Ramp.sites_truth])
      (by rw [Ramp.sites_union,Ramp.sites_truth,Ramp.sites_read]; exact union_subset hJ hy)
      (by rwa [Ramp.sites_truth]),Bridge.cmi_excess ν X (Ramp.truth_disjoint hd)]
  unfold Bridge.excess increment
  dsimp only
  have e₁ : truth P ∪ (truth J ∪ Y.read) ∪ truth T = labels (J ∪ P ∪ T) (tags Y) := by
    rw [hl,Ramp.truth_union,Ramp.truth_union]; ac_rfl
  have e₂ : truth P ∪ (truth J ∪ Y.read) = labels (J ∪ P) (tags Y) := by
    rw [hl,Ramp.truth_union]; ac_rfl
  have e₃ : truth J ∪ Y.read ∪ truth T = labels (J ∪ T) (tags Y) := by
    rw [hl,Ramp.truth_union]; ac_rfl
  rw [e₁,e₂,e₃,← hl J,hc _ (union_subset (union_subset hJ hP) hT),hc _ hJ,
    hc _ (union_subset hJ hP),hc _ (union_subset hJ hT)]
  exact four (hi _) (hi _) (hi _) (hi _)

/-- Small information after the panel gives a small positive part. -/
theorem positive (hJ : J ⊆ U) (hP : P ⊆ U) (hT : T ⊆ U) (hy : Y.support ⊆ U)
    (hd : Disjoint P T) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (h : UniqueCFT.Entropy.cmi (Ramp.Shell.H ν X U) (truth P) (truth J ∪ Y.read) (truth T) ≤ ε) :
    Integrable (increment β ν X U J P T Y) (Ramp.White.law ν X) ∧
      (∫ p, max (increment β ν X U J P T Y p) 0 ∂Ramp.White.law ν X) ≤ 3 * √ε := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cancel (X := X) hν hJ hP hT hy
  have hi : Integrable (increment β ν X U J P T Y) (Ramp.White.law ν X) := by
    have := (negative (X := X) hν hJ hP hT hy hd).finite.neg
    simpa only [Pi.neg_def,neg_neg] using this
  have hc := h₁.cancel h₂ h₃ h₄ (meet hd) (union_subset
    (Ramp.Budget.Centered.labels_subset subset_union_left (Subset.refl _))
    (Ramp.Budget.Centered.labels_subset (union_subset_union subset_union_left (Subset.refl _))
      (Subset.refl _)))
  have hm : Measurable (fun p => -increment β ν X U J P T Y p) := by
    rw [funext negative_eq]
    exact ((h₁.meas.add h₂.meas).sub h₃.meas).sub h₄.meas
  rw [← funext negative_eq] at hc
  obtain ⟨he,he'⟩ := Ramp.Dual.exp_of_lintegral hm
    (hc.trans (by simp : (1 : ENNReal) = ENNReal.ofReal (Real.exp 0)))
  exact ⟨hi,positive_part hi he (he'.trans Real.exp_zero) hε hε'
    ((mean_increment hν hJ hP hT hy hd).trans_le h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
