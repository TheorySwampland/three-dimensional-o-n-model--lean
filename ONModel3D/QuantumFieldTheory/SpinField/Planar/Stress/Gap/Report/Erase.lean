module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
public import ONModel3D.StatisticalMechanics.FiniteDLR
import Mathlib.Probability.ProductMeasure

/-!
# Removing the spins of a finite hole

A positive weight cancels all bonds incident to the hole, including
internal bonds. The remaining independent reference spins integrate
to one. The identity holds for every bounded Borel reading of the
remaining spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open scoped Topology InnerProductSpace

variable {I Ω Λ : Finset Site} {X : Observable}

def freeLaw (Ω : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi Ω 0 (exterior 0)

/-- The unnormalized change of measure deleting `I` and its incident bonds. -/
def holeWeight (I : Finset Site) : Observable := fun σ =>
  Real.exp (-(betaChi * ∑ e ∈ incidentBonds I,
    ⟪(σ e.1).val, (σ (StatisticalMechanics.target e)).val⟫_ℝ))

theorem holeWeight_pos (I : Finset Site) (σ : SpinConfiguration 2) : 0 < holeWeight I σ :=
  Real.exp_pos _

theorem holeWeight_continuous (I : Finset Site) : Continuous (holeWeight I) := by
  unfold holeWeight
  fun_prop

theorem holeWeight_support (I : Finset Site) :
    DependsOn (holeWeight I) (neighborhood I : Set Site) := by
  intro σ τ h
  unfold holeWeight
  congr 3
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h _ (endpoints_mem he).1, h _ (endpoints_mem he).2]

theorem integral_freeLaw (Ω : Finset Site) (hX : Measurable X) :
    (∫ σ, X σ ∂(freeLaw Ω).toMeasure) =
      finiteExpectation betaChi Ω 0 (fun η => X (fillRegion Ω (exterior 0) η)) := by
  rw [freeLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hX.aestronglyMeasurable,
    integral_patternLaw]

private theorem hole_product (hi : neighborhood I ⊆ Ω) (η : Pattern 2 Ω) :
    holeWeight I (fillRegion Ω (exterior 0) η) * ONModel3D.weight betaChi Ω 0 η =
      ONModel3D.weight betaChi (Ω \ I) 0 (Finset.restrict₂ (π := fun _ => Spin 2)
        (show Ω \ I ⊆ Ω from Finset.sdiff_subset) η) := by
  let T := StatisticalMechanics.target
  let Λ := Ω \ I
  have hh : Λ ⊆ Ω := Finset.sdiff_subset
  let ξ := Finset.restrict₂ (π := fun _ => Spin 2) hh η
  let σ := fillRegion Ω (exterior 0) η
  let F := field Ω 0 η
  let G := field Λ 0 ξ
  let L (e : Site × Fin 3) := ⟪F e.1, F (T e)⟫_ℝ
  let R (e : Site × Fin 3) := ⟪G e.1, G (T e)⟫_ℝ
  let J (e : Site × Fin 3) := ⟪(σ e.1).val, (σ (T e)).val⟫_ℝ
  have hF (x) (hx : x ∈ Ω) : F x = (σ x).val := by
    simp only [F, field, σ, fillRegion, dite_eq_left hx]
  have hG (x) (hx : x ∈ I) : G x = 0 := by
    have h : x ∉ Λ := fun h => (Finset.mem_sdiff.mp h).2 hx
    simp only [G, field, dite_eq_right h, Pi.zero_apply]
  have hfg (x) (hx : x ∉ I) : F x = G x := by
    by_cases h : x ∈ Ω
    · have ht : x ∈ Λ := Finset.mem_sdiff.mpr ⟨h, hx⟩
      simp only [F, G, field, dite_eq_left h, dite_eq_left ht]
      rfl
    · simp only [F, G, field, dite_eq_right h, dite_eq_right (show x ∉ Λ from fun he => h (hh he))]
  have he : ∑ e ∈ incidentBonds Λ, R e = ∑ e ∈ incidentBonds Ω, R e := by
    refine Finset.sum_subset (incident_mono hh) fun e _ he => ?_
    have hx := (not_or.mp (mt mem_incident.mpr he)).1
    simp [R, G, field, hx]
  have hsub : (∑ e ∈ incidentBonds Ω, L e) - (∑ e ∈ incidentBonds Λ, R e) =
      ∑ e ∈ incidentBonds I, J e := by
    rw [he, ← Finset.sum_sub_distrib]
    have hz : ∑ e ∈ incidentBonds I, (L e - R e) = ∑ e ∈ incidentBonds Ω, (L e - R e) := by
      refine Finset.sum_subset (incident_mono ((subset_neighborhood I).trans hi)) fun e _ he => ?_
      obtain ⟨hx, hy⟩ := not_or.mp (mt mem_incident.mpr he)
      dsimp only [L, R]
      rw [hfg _ hx, hfg _ hy, sub_self]
    rw [← hz]
    refine Finset.sum_congr rfl fun e hi' => ?_
    dsimp only [L, R, J]
    rw [hF _ (hi (endpoints_mem hi').1), hF _ (hi (endpoints_mem hi').2)]
    rcases mem_incident.mp hi' with hx | hy
    · rw [hG _ hx, inner_zero_left, sub_zero]
    · rw [hG _ hy, inner_zero_right, sub_zero]
  change Real.exp (-(betaChi * ∑ e ∈ incidentBonds I, J e)) *
    Real.exp (betaChi * ∑ e ∈ incidentBonds Ω, L e) =
      Real.exp (betaChi * ∑ e ∈ incidentBonds Λ, R e)
  rw [← Real.exp_add, ← hsub]
  ring_nf

private theorem free_hole (hi : neighborhood I ⊆ Ω)
    (hX : Measurable X) (hx : DependsOn X (↑(Ω \ I) : Set Site)) :
    (∫ σ, X σ * holeWeight I σ ∂(freeLaw Ω).toMeasure) =
      ((∫ η, ONModel3D.weight betaChi (Ω \ I) 0 η ∂reference 2 (Ω \ I)) /
        (∫ η, ONModel3D.weight betaChi Ω 0 η ∂reference 2 Ω)) *
          ∫ σ, X σ ∂(freeLaw (Ω \ I)).toMeasure := by
  let Λ := Ω \ I
  have hh : Λ ⊆ Ω := Finset.sdiff_subset
  let F := fun η : Pattern 2 Λ =>
    X (fillRegion Λ (exterior 0) η) * ONModel3D.weight betaChi Λ 0 η
  have hF : Measurable F := (hX.comp (continuous_fill _ _).measurable).mul
    (continuous_weight _ _ _).measurable
  have he : reference 2 Λ =
      (reference 2 Ω).map (Finset.restrict₂ (π := fun _ => Spin 2) hh) :=
    isProjectiveMeasureFamily_pi (fun _ : Site => sphereLaw 2) Ω Λ hh
  have hv : (∫ η, X (fillRegion Ω (exterior 0) η) * holeWeight I (fillRegion Ω (exterior 0) η) *
      ONModel3D.weight betaChi Ω 0 η ∂reference 2 Ω) = ∫ η, F η ∂reference 2 Λ := by
    rw [he, integral_map (Finset.measurable_restrict₂ (X := fun _ => Spin 2)
      hh).aemeasurable hF.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun η => ?_)
    dsimp only [F]
    rw [mul_assoc, hole_product hi]
    exact congrArg (· * _) (hx fun x hx' => by
      have h₁ : x ∈ Λ := hx'
      simp only [fillRegion, dite_eq_left h₁, dite_eq_left (hh h₁)]
      rfl)
  rw [integral_freeLaw (X := fun σ => X σ * holeWeight I σ) _
    (hX.mul (holeWeight_continuous I).measurable), integral_freeLaw _ hX]
  dsimp only [finiteExpectation]
  erw [hv]
  have hp := (partition_pos (N := 2) betaChi Λ 0).ne'
  have h (x y z : ℝ) (hy : y ≠ 0) : x / z = y / z * (x / y) := by
    rw [mul_comm, ← mul_div_assoc, div_mul_cancel₀ _ hy]
  exact h (∫ η, F η ∂reference 2 Λ) _ _ hp

theorem integral_holeWeight (hi : neighborhood I ⊆ Ω)
    (hX : IsBoundedObservable X) (hx : DependsOn X (↑(Ω \ I) : Set Site)) :
    (∫ σ, X σ * holeWeight I σ ∂(freeLaw Ω).toMeasure) =
      (∫ σ, holeWeight I σ ∂(freeLaw Ω).toMeasure) *
        ∫ σ, X σ ∂(freeLaw (Ω \ I)).toMeasure := by
  have hc := free_hole hi (X := fun _ => 1) measurable_const (fun _ _ _ => rfl)
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at hc
  rw [hc]
  exact free_hole hi hX.1 hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
