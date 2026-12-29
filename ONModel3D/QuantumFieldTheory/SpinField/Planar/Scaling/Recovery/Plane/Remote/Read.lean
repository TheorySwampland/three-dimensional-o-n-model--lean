module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

/-! The angular posterior with no auxiliary reports is the usual
conditional mean of an observable on the original spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote

open Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window.Ramp
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Gap.Report (Test)
open Shell.Fisher (read_integral next_on)
open Cell (information information_le)
open LayerBridge.Exterior (read)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {U R B P : Finset Site} {F : Ω → ℝ}

/-- Evaluate the observable after filling in the unread spins. -/
def markAt (B : Finset Site) (F : Ω → ℝ) (p : Sample) (e : Pattern 2 B) : ℝ :=
  F ((Magnetic.fill B (p,e)).1.1)

/-- Posterior prediction using just the retained true-angle record. -/
def forecast (ν : ProbabilityMeasure Ω) (U R B : Finset Site) (F : Ω → ℝ) (p : Sample) : ℝ :=
  ∫ e, markAt B F p e ∂Magnetic.reading ν 1 U R ∅ ∅ p B

theorem original_law (ν : ProbabilityMeasure Ω) :
    MeasurePreserving (fun p : Sample => p.1.1) (Magnetic.law ν 1 ∅) ν.toMeasure :=
  (White.spin_law 1 ν).comp (Magnetic.marginal ν 1 ∅)

theorem markAt_test (hF : Test F 1) (B : Finset Site) (p : Sample) :
    Test (markAt B F p) 1 :=
  hF.comp ((measurable_fill B).fst.fst.comp measurable_prodMk_left)

theorem forecast_test (hB : B ⊆ U \ R) (hF : Test F 1) :
    Test (forecast ν U R B F) 1 := by
  refine ⟨?_, fun p => (markAt_test hF B p).mean _⟩
  have hm : Measurable (Function.uncurry (fun p => nextDensity ν 1 U R ∅ ∅ p B)) :=
    ((measurable_density ..).comp (measurable_fill B)).div
      ((measurable_density ..).comp measurable_fst)
  unfold forecast
  simp_rw [integral_reading_density ν 1 ∅ ∅ _ hB]
  exact ((hm.mul (hF.1.comp (measurable_fill B).fst.fst)).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 B)).measurable

theorem forecast_on (hB : B ⊆ U \ R) (hP : P ⊆ R ∪ B)
    (hF : DependsOn F (P : Set Site)) :
    On R ∅ ∅ (forecast ν U R B F) := by
  intro p q hs h₁ h₂
  simp only [forecast,integral_reading_density ν 1 ∅ ∅ _ hB]
  refine integral_congr_ae (.of_forall fun e => congrArg₂ (· * ·) ?_ ?_)
  · exact next_on ν 1 R B (by simp) (by simp) e p q hs h₁ h₂
  apply hF
  intro i hi
  by_cases hib : i ∈ B
  · simp [Magnetic.fill,White.fill,fillRegion,hib]
  simp [Magnetic.fill,White.fill,fillRegion,hib,hs i ((mem_union.mp (hP hi)).resolve_right hib)]

private def withSpin (p : Sample) (σ : Ω) : Sample := ((σ,p.1.2),p.2)

private theorem measurable_withSpin (p : Sample) : Measurable (withSpin p) :=
  (measurable_id.prodMk measurable_const).prodMk measurable_const

/-- Identification on the sampling space allows use of the angular
Pinsker bound without changing the conditioning sigma algebra. -/
theorem forecast_ae (hν : IsFreeBoundaryState betaChi ν) (hR : R ⊆ U)
    (hB : B ⊆ U \ R) (hP : P ⊆ R ∪ B) (hF : Test F 1)
    (hdep : DependsOn F (P : Set Site)) :
    forecast ν U R B F =ᵐ[Magnetic.law ν 1 ∅]
      fun p => ν.toMeasure[F | information (R : Set Site)] p.1.1 := by
  let ρ := Magnetic.law ν 1 ∅
  obtain ⟨p₀⟩ := nonempty_of_isProbabilityMeasure ρ
  let g := forecast ν U R B F ∘ withSpin p₀
  have hfore := forecast_test (ν := ν) hB hF
  have hon := forecast_on (ν := ν) hB hP hdep
  have he (p : Sample) : forecast ν U R B F p = g p.1.1 :=
    hon p (withSpin p₀ p.1.1) (fun _ _ => rfl) (by simp) (by simp)
  have hmg : Measurable[information (R : Set Site)] g :=
    Cell.measurable_local (hfore.1.comp (measurable_withSpin p₀))
      (fun σ τ h => hon (withSpin p₀ σ) (withSpin p₀ τ) (fun _ hi => h _ hi) (by simp) (by simp))
  have hg : Test g 1 := hfore.comp (measurable_withSpin _)
  have hgg : g =ᵐ[ν.toMeasure] ν.toMeasure[F | information (R : Set Site)] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (information_le _) (hF.integrable _)
      (fun _ _ _ => (hg.integrable _).integrableOn) ?_ hmg.stronglyMeasurable.aestronglyMeasurable
    intro A hA _
    have hA' := hA
    rw [Cell.information_eq] at hA'
    let H : Ω → ℝ := A.indicator F
    have hH : Test H 1 := by
      refine ⟨hF.1.indicator hA'.1,?_⟩
      intro σ
      by_cases h : σ ∈ A
      · simpa [H,h] using hF.2 σ
      simp [H,h]
    let H' : Sample → ℝ := fun p => H p.1.1
    have hH' : Test H' 1 := hH.comp (original_law ν).measurable
    have hHOn : On (R ∪ B) ∅ ∅ H' := by
      intro p q hs _ _
      have hm := hA'.2 p.1.1 q.1.1 (fun i hi => hs i (mem_union_left _ hi))
      have hf := hdep (fun i hi => hs i (hP hi))
      by_cases ht : p.1.1 ∈ A
      · simp [H',H,ht,hm.mp ht,hf]
      have ht' : q.1.1 ∉ A := fun hu => ht (hm.mpr hu)
      simp [H',H,ht,ht']
    have hi := (read_integral (ν := ν) (D := ∅) (A := ∅) 1
      (resamplesWindow_of_gibbs (free_isGibbs hν) U) hR (hB.trans sdiff_subset)
      (by simp) (by simp) hH'.1 hHOn (hH'.integrable ρ)).2
    have hfill (p : Sample) (e : Pattern 2 B) :
        (Magnetic.fill B (p,e)).1.1 ∈ A ↔ p.1.1 ∈ A :=
      hA'.2 _ _ (fun i hi => by
        have hb : i ∉ B := fun hb => (mem_sdiff.mp (hB hb)).2 hi
        simp [Magnetic.fill,White.fill,fillRegion,hb])
    have heq (p : Sample) :
        (∫ e, H' (Magnetic.fill B (p,e)) ∂Magnetic.reading ν 1 U R ∅ ∅ p B) =
          A.indicator g p.1.1 := by
      by_cases hp : p.1.1 ∈ A
      · rw [Set.indicator_of_mem hp,← he p,forecast]
        exact integral_congr_ae (.of_forall fun e => Set.indicator_of_mem ((hfill p e).mpr hp) _)
      calc
        _ = ∫ _ : Pattern 2 B, (0:ℝ) ∂Magnetic.reading ν 1 U R ∅ ∅ p B :=
          integral_congr_ae (.of_forall fun e =>
            Set.indicator_of_notMem (fun h => hp ((hfill p e).mp h)) _)
        _ = _ := by simp [hp]
    simp_rw [heq] at hi
    have hgi : Measurable (A.indicator g) := hg.1.indicator hA'.1
    have hmap (V : Ω → ℝ) (hV : Measurable V) :
        (∫ p, V p.1.1 ∂ρ) = ∫ σ, V σ ∂ν.toMeasure := by
      calc
        _ = ∫ σ, V σ ∂ρ.map (fun p : Sample => p.1.1) :=
          (integral_map (μ := ρ) (original_law ν).measurable.aemeasurable
            hV.aestronglyMeasurable).symm
        _ = _ := by rw [(original_law ν).map_eq]
    change (∫ p, A.indicator g p.1.1 ∂ρ) = ∫ p, H p.1.1 ∂ρ at hi
    rw [hmap _ hgi,hmap _ hH.1,integral_indicator hA'.1,show H = A.indicator F from rfl,
      integral_indicator hA'.1] at hi
    exact hi
  exact ((original_law ν).quasiMeasurePreserving.ae_eq_comp hgg).mono fun p hp => (he p).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote
end
