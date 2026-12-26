module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Quiet

/-! Take the free exhaustion after the schedule has been fixed. The threshold for the current radius is uniform over the finite range of lookback lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Relative.Probe (frame frame_inside frame_outside)
open Bridge.Prediction (observedSites mem_observedSites mem_region)
variable {y : ↥Λ} {T : Finset ↥Λ} {f : (↥Λ → ℝ) → ℝ≥0∞}
    {w : Stage Λ} {γ C K δ η τ : ℝ} {i d r N L k₀ k J : ℕ} {l : List Segment}

open Local (outerRecord)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def Available (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ γ C : ℝ)
    (S : Finset ℕ) (v : ℕ) :=
  outerRecord ν v → ∀ p : Site, ∀ᶠ Λ : Finset Site in atTop,
    ∀ d ∈ S, Margin.Estimate ν ρ γ C d v p Λ

theorem available_on {P : ℕ → Prop}
    (hν : IsFreeBoundaryState betaChi ν) (hq : Profile.Quiet ν P)
    (hρ : 0 ≤ ρ) (hu : ρ < 3) (hg : γ < 1) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ S : Finset ℕ, (∀ d ∈ S, b < d) →
      ∀ᶠ v in atTop, P v → Available ν ρ γ C S v := by
  obtain ⟨A,m,hA,hp⟩ := Margin.price_after_on hν hq hρ hu hg
  refine ⟨A,m,hA,fun S hS => ?_⟩
  filter_upwards [(eventually_all_finset S).mpr fun d hd => hp d (hS d hd)] with v hv hP hr p
  exact (eventually_all_finset S).mpr fun d hd => hv d hd hP hr p

theorem available {F : Critical.Spacing → SpinConfiguration 2 → Field 2}
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hρ : 0 ≤ ρ) (hu : ρ < 3) (hg : γ < 1) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ S : Finset ℕ, (∀ d ∈ S, b < d) →
      ∀ᶠ v in atTop, Available ν ρ γ C S v := by
  simpa only [true_implies] using
    available_on hν (Profile.Quiet.of_vanishing hν hF hW (fun _ => True)) hρ hu hg

theorem priced_on {P : ℕ → Prop} {S : Finset ℕ} {R : ℕ}
    (hL : Admissible (dyadicLog (boxSum ν)) η k₀ k J N l) (hη : 0 ≤ η)
    (hp : ∀ v ≥ R, P v → Available ν ρ γ C S v) (L : ℕ) (K δ τ : ℝ) :
    ∀ᶠ Ω : Finset Site in atTop, ∀ a : ↥Ω, ∀ i : ℕ, ∀ hi : i < l.length,
      R ≤ l[i].v → P l[i].v → ∀ d ∈ S,
        (atIndex a L N K δ τ k₀ k J l i hi).Priced ν ρ γ C d := by
  have hh (v) (hv : v ∈ Finset.Icc R N) :
      ∀ᶠ Ω : Finset Site in atTop, ∀ p ∈ box ((L+1)*2^N), P v → outerRecord ν v →
        ∀ d ∈ S, Margin.Estimate ν ρ γ C d v p Ω := by
    refine (eventually_all_finset _).mpr fun p _ => ?_
    by_cases hr : P v ∧ outerRecord ν v
    · exact (hp v (Finset.mem_Icc.mp hv).1 hr.1 hr.2 p).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ hP h => (hr ⟨hP,h⟩).elim
  filter_upwards [(eventually_all_finset _).mpr hh] with Ω h a i hi hv hP d hd x hx
  have hm := List.getElem_mem hi
  refine h _ (Finset.mem_Icc.mpr ⟨hv,hL.bounded _ hm⟩) x.val ?_ hP
    ((hL.valid _ hm).record hη) _ hd
  rw [box_mem_iff]
  intro t
  have he := (mem_ends.mp (show x ∈ Crossing.ends Ω L (2^N) from hx)).2 t
  exact ⟨he.1,he.2.le⟩

theorem priced {S : Finset ℕ} {R : ℕ}
    (hL : Admissible (dyadicLog (boxSum ν)) η k₀ k J N l) (hη : 0 ≤ η)
    (hp : ∀ v ≥ R, Available ν ρ γ C S v) (L : ℕ) (K δ τ : ℝ) :
    ∀ᶠ Ω : Finset Site in atTop, ∀ a : ↥Ω, ∀ i : ℕ, ∀ hi : i < l.length,
      R ≤ l[i].v → ∀ d ∈ S, (atIndex a L N K δ τ k₀ k J l i hi).Priced ν ρ γ C d := by
  simpa only [true_implies] using
    priced_on (P := fun _ => True) hL hη (fun v hv _ => hp v hv) L K δ τ

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
