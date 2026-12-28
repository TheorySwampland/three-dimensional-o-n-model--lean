module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Density

/-! # The density of any subcollection of an experimental record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {ν : Channel.State} {U : Finset Site} {A : Finset Tag} {F G : Finset Entry}

/-- Every spin used by the record belongs to the resampled window. -/
def Inside (U : Finset Site) (F : Finset Entry) : Prop :=
  ∀ i ∈ F, support i ⊆ U

theorem Inside.mono (h : Inside U G) (hf : F ⊆ G) : Inside U F :=
  fun i hi => h i (hf hi)

theorem Inside.union (hf : Inside U F) (hg : Inside U G) : Inside U (F ∪ G) :=
  fun i hi => (mem_union.mp hi).elim (hf i) (hg i)

theorem inside_restrict (U : Finset Site) (F : Finset Entry) : Inside U (restrict U F) :=
  fun _ hi => (mem_filter.mp hi).2

theorem Inside.truth (h : Inside U F) : F.toLeft.toLeft ⊆ U :=
  fun i hi => h (.inl (.inl i)) (mem_toLeft.mp (mem_toLeft.mp hi)) (mem_singleton_self _)

theorem Inside.white (h : Inside U F) : ∀ j ∈ F.toLeft.toRight, j.1 ∈ U :=
  fun j hj => h (.inl (.inr j)) (mem_toLeft.mp (mem_toRight.mp hj)) (mem_singleton_self _)

theorem Inside.magnetic (h : Inside U F) : ∀ j ∈ F.toRight, j.2.1 ⊆ U :=
  fun j hj => h (.inr j) (mem_toRight.mp hj)

theorem sub_right (h : F ⊆ G) : F.toRight ⊆ G.toRight :=
  fun _ hi => mem_toRight.mpr (h (mem_toRight.mp hi))

theorem decompose (F : Finset Entry) :
    labels (White.labels F.toLeft.toLeft F.toLeft.toRight) F.toRight = F := by
  have h (L : Finset Label) : White.labels L.toLeft L.toRight = L := by
    ext i
    cases i <;> simp [White.labels,truth]
  rw [h,labels_eq]

def likelihood (ν : Channel.State) (X : ℝ) (U : Finset Site) (F : Finset Entry) :=
  density ν X U F.toLeft.toLeft F.toLeft.toRight F.toRight

def score (ν : Channel.State) (X : ℝ) (U : Finset Site) (F : Finset Entry) (p : Sample) :=
  Real.log (likelihood ν X U F p)

theorem score_integrable (ν : Channel.State) (X : ℝ) (U : Finset Site)
    (F : Finset Entry) (A : Finset Tag) :
    Integrable (score ν X U F) (law ν X A) :=
  log_integrable ..

theorem score_density (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hf : Inside U F) (ha : F.toRight ⊆ A) :
    Dual.Density same base (law ν X A) F (score ν X U F) := by
  have h := law_density X hν hf.truth hf.white hf.magnetic ha
  rw [decompose] at h
  exact h

theorem H_eq (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (hf : Inside U F) (ha : F.toRight ⊆ A) :
    H ν X F = (∑ i ∈ F, charge ν X i) - ∫ p, score ν X U F p ∂law ν X A := by
  rw [H,← cost_eq ν X ha,(score_density X hν hf ha).compute]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
