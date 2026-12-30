module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Rejection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Ring

/-! Once the spins are known, recording their reports adds no information. -/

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

variable {U J : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {F : Finset Entry} {i : Entry}

theorem density_white (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (A : Finset Tag) {j : White.Tag} (hj : j ∉ D) (hs : j.1 ∈ J) (p : Sample) :
    density β ν X U J (insert j D) A p =
      density β ν X U J D A p * Real.exp (Ramp.White.entry X j p.1) := by
  unfold density
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he := White.entry_on (X := X) (j := j)
    (x := (fill (U \ J) (p,η)).1) (y := p.1)
    (by simp [fill,White.fill,fillRegion,hs]) rfl
  simp only [weight,White.weight,sum_insert hj,he,Real.exp_add]
  ring

theorem density_magnetic (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (D : Finset White.Tag) {j : Tag} (hj : j ∉ A) (hs : j.2.1 ⊆ J) (p : Sample) :
    density β ν X U J D (insert j A) p =
      density β ν X U J D A p * channel j p := by
  unfold density
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have he : channel j (fill (U \ J) (p,η)) = channel j p := by
    unfold channel Relay.trial
    rw [Relay.reading_congr (F := j.2.1) (σ := (fill (U \ J) (p,η)).1.1) (τ := p.1.1)
      (fun i hi => by simp [fill,White.fill,fillRegion,hs hi]) j.2.2]
    rfl
  simp only [weight,factor,prod_insert hj,he]
  ring

theorem score_insert (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (hi : i ∉ F) (hs : Magnetic.support i ⊆ F.toLeft.toLeft) (p : Sample) :
    score β ν X U (insert i F) p = score β ν X U F p + fee X i p := by
  rcases i with (x | j) | j
  · exact (hi (mem_toLeft.mp (mem_toLeft.mp (hs (mem_singleton_self x))))).elim
  · have h₁ : (insert (Sum.inl (.inr j)) F).toLeft.toLeft = F.toLeft.toLeft := by
      ext x
      simp
    have h₂ : (insert (Sum.inl (.inr j)) F).toLeft.toRight = insert j F.toLeft.toRight := by
      ext k
      simp
    have h₃ : (insert (Sum.inl (.inr j)) F).toRight = F.toRight := by ext k; simp
    have hj : j ∉ F.toLeft.toRight := fun h => hi (mem_toLeft.mp (mem_toRight.mp h))
    unfold score likelihood
    rw [h₁,h₂,h₃,density_white ν X U _ hj (hs (mem_singleton_self _)),
      Real.log_mul (density_pos ..).ne' (Real.exp_ne_zero _),Real.log_exp]
    rfl
  · have h₁ : (insert (Sum.inr j) F).toLeft = F.toLeft := by ext x; simp
    have h₂ : (insert (Sum.inr j) F).toRight = insert j F.toRight := by ext k; simp
    have hj : j ∉ F.toRight := fun h => hi (mem_toRight.mp h)
    unfold score likelihood
    rw [h₁,h₂,density_magnetic ν X U _ hj hs,
      Real.log_mul (density_pos ..).ne' (channel_pos ..).ne']
    rfl

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

open UniqueCFT.Entropy

variable {ν : Channel.State} {U : Finset Site} {F G : Finset Entry} {i : Entry}

theorem known_on (hν : ResamplesWindow β U ν) (X : ℝ)
    (hf : Inside U F) (hs : Magnetic.support i ⊆ F.toLeft.toLeft) :
    H ν X (insert i F) = H ν X F := by
  by_cases hi : i ∈ F
  · rw [insert_eq_of_mem hi]
  let A := (insert i F).toRight
  have hA : F.toRight ⊆ A := sub_right (subset_insert i F)
  have hi' : Inside U (insert i F) := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hs.trans hf.truth
    exact hf j hj
  have hu : ∀ j : Tag, i = .inr j → j ∈ A := by
    rintro j h
    exact mem_toRight.mpr (by rw [← h]; exact mem_insert_self _ _)
  rw [H_eq X hν hi' (Subset.refl A),H_eq X hν hf hA,sum_insert hi]
  simp only [score_insert ν X U hi hs]
  rw [integral_add (score_integrable ..) (fee_integrable ..),fee_charge ν X hu]
  ring

theorem known (hν : ResamplesWindow β U ν) (X : ℝ)
    (hs : Magnetic.support i ⊆ F.toLeft.toLeft) :
    localH ν X U (insert i F) = localH ν X U F := by
  unfold localH Magnetic.restrict
  rw [filter_insert]
  split
  · rename_i h
    refine known_on hν X (inside_restrict U F) ?_
    intro x hx
    exact mem_toLeft.mpr (mem_toLeft.mpr (mem_filter.mpr
      ⟨mem_toLeft.mp (mem_toLeft.mp (hs hx)),singleton_subset_iff.mpr (h hx)⟩))
  rfl

theorem generate (hν : ResamplesWindow β U ν) (X : ℝ)
    (h : ∀ i ∈ G, Magnetic.support i ⊆ F.toLeft.toLeft) :
    localH ν X U (F ∪ G) = localH ν X U F := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert i G hi ih =>
    rw [union_insert,known hν X (F := F ∪ G) (i := i) (fun x hx =>
      mem_toLeft.mpr (mem_toLeft.mpr (mem_union_left _
        (mem_toLeft.mp (mem_toLeft.mp (h i (mem_insert_self _ _) hx))))))]
    exact ih fun j hj => h j (mem_insert_of_mem hj)

theorem private_channels (hν : ResamplesWindow β U ν) (X : ℝ) (P : Finset Entry)
    (h : ∀ i ∈ G, Magnetic.support i ⊆ F.toLeft.toLeft) :
    cmi (localH ν X U) P F G = 0 := by
  have ht : ∀ i ∈ G, Magnetic.support i ⊆ (P ∪ F).toLeft.toLeft :=
    fun i hi _ hx => mem_toLeft.mpr (mem_toLeft.mpr
      (mem_union_right _ (mem_toLeft.mp (mem_toLeft.mp (h i hi hx)))))
  rw [cmi,generate hν X h,generate hν X ht]
  ring

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) (J : Finset Site) {U Q : Finset Site}
    {D : Finset White.Tag} {A : Finset Tag} {j : Tag}

theorem prediction_on (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hj : j.2.1 ⊆ U) (i : Fin 2) :
    On J D A fun p => prediction β ν X U J D A p j i := by
  intro p q h₁ h₂ h₃
  have hc : Continuous (fun σ => Relay.clipped (Relay.reading j.2.1 j.2.2 σ) i) :=
    (Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2)
  simp only [prediction]
  rw [state_average ν X U J D A p hc.measurable,
    state_average ν X U J D A q hc.measurable,density_on ν X J hd ha p q h₁ h₂ h₃]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun η => ?_))
  have he : ∀ i ∈ U, (fill (U \ J) (p,η)).1.1 i = (fill (U \ J) (q,η)).1.1 i := by
    intro i hi
    by_cases ht : i ∈ J
    · simp [fill,White.fill,fillRegion,ht,h₁ i ht]
    · simp [fill,White.fill,fillRegion,hi,ht]
  have ht : Relay.reading j.2.1 j.2.2 (fillRegion (U \ J) p.1.1 η) =
      Relay.reading j.2.1 j.2.2 (fillRegion (U \ J) q.1.1 η) :=
    Relay.reading_congr (fun i hi => he i (hj hi)) _
  dsimp only
  rw [weight_on ν X hd ha _ _ he h₂ h₃,ht]

variable {J}

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Magnetic
end
