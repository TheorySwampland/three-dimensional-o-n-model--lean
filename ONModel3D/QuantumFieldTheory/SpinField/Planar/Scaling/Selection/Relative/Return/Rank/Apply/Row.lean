module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Choice.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Mirror.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Mirror.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Test
import Mathlib.Tactic.Linarith

/-! Apply the scalar covariance bound to the sign tests of a
probability row on one side of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter StatisticalMechanics Finset
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell (information information_le information_eq)
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow predictedRow predicted_simplex rowDistance)
open Mirror (report finiteFace report_le_finite)
open Stiffness.Markov (level mirror)

local notation "Ω" => SpinConfiguration 2
local notation "ambient" => (MeasurableSpace.pi : MeasurableSpace Ω)

variable {ν : ProbabilityMeasure Ω} {ι : Type} [Fintype ι]
    {p : Site} {h m B s : ℕ} {Q : Finset Site} {A : Ω → ι → ℝ}

theorem predictedDistance_two (hA : Measurable A) (hprob : ∀ σ, ProbabilityRow (A σ)) :
    lpNorm (fun σ => rowDistance (predictedRow ν.toMeasure (finiteFace m) A σ)
      (predictedRow ν.toMeasure (report p h m) A σ)) 2 ν.toMeasure ≤ 2 := by
  have hX : finiteFace m ≤ ambient := information_le _
  have hZ : report p h m ≤ ambient := information_le _
  have hm (i : ι) : AEStronglyMeasurable (fun σ => A σ i) ν.toMeasure := ((measurable_pi_apply i).comp hA).aestronglyMeasurable
  exact rowDistance_lpNorm_le_two
    (fun _ => stronglyMeasurable_condExp.aestronglyMeasurable.mono hX)
    (fun _ => stronglyMeasurable_condExp.aestronglyMeasurable.mono hZ)
    (predicted_simplex (μ := ν.toMeasure) hX (.of_forall hprob) hm)
    (predicted_simplex (μ := ν.toMeasure) hZ (.of_forall hprob) hm)

theorem controlledRow (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hQ : Q ⊆ box (B*s)) (hQd : ∀ x ∈ Q, x 0 ≤ -400*(s:ℤ))
    {D η : ℝ} (hD : 0 ≤ D) (hctl : Forecast.controls ν p h m B s D)
    (hA : Measurable[information (Q : Set Site)] A) (hprob : ∀ σ, ProbabilityRow (A σ))
    {k : ℕ} {W : Ω → Fin k → ι → ℝ} {α : Ω → Fin k → ℝ}
    (hW : Measurable[report p h m] W)
    (hα : ∀ j, Integrable (fun ω => α ω j) ν.toMeasure)
    (hprod : ∀ j i, Integrable (fun ω => α ω j * W ω j i) ν.toMeasure)
    (hη : (∫ σ, rowDistance (predictedRow ν.toMeasure (finiteFace m) A σ)
      (fun i => ∑ j, α σ j * W σ j i) ∂ν.toMeasure) ≤ η) :
    lpNorm (fun σ => rowDistance (predictedRow ν.toMeasure (finiteFace m) A σ)
      (predictedRow ν.toMeasure (report p h m) A σ)) 2 ν.toMeasure ≤
      Real.sqrt (16*((k:ℝ)+1)^2*(D+2*η)) := by
  let J := record p h (box m)
  have hJ : (J : Set Site) ⊆ level 0 0 := fun _ hj => (mem_filter.mp hj).2.1
  have hZ := information_le (J : Set Site)
  have hQlower : information (Q : Set Site) ≤ Mirror.lower := by
    rw [Mirror.lower,information_eq,information_eq]
    refine CenterPlane.observed_mono fun x hx => ?_
    have hx' := hQd x hx
    have hs' : (1:ℤ) ≤ s := by exact_mod_cast hs
    change x 0 < 0
    omega
  obtain ⟨hP,hPd⟩ := Mirror.reflected_box hQ (d := 400*(s:ℤ)) (by simpa only [neg_mul] using hQd)
  have hcov := Mirror.measurable_covariance hν hJ (hctl (Q.image (mirror 0 0)) Q hP hQ hPd hQd)
  have htest := Mirror.finite_tests (δ := Real.sqrt D) hν hQlower hA hprob (p := p) (h := h) (n := m)
    (by simpa only [Real.sq_sqrt hD] using hcov)
  let ρ := predictedRow ν.toMeasure (finiteFace m) A
  let τ := predictedRow ν.toMeasure (report p h m) A
  let π := predictedRow ν.toMeasure (report p h m) ρ
  have hX : finiteFace m ≤ ambient := information_le _
  have hρ (i : ι) : AEStronglyMeasurable (fun σ => ρ σ i) ν.toMeasure :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono hX
  have hτ (i : ι) : AEStronglyMeasurable (fun σ => τ σ i) ν.toMeasure :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono hZ
  have hAi (i : ι) : AEStronglyMeasurable (fun σ => A σ i) ν.toMeasure :=
    (((measurable_pi_apply i).comp hA).mono (information_le _) le_rfl).aestronglyMeasurable
  have hρp := predicted_simplex hX (.of_forall hprob) hAi
  have hb := Test.predicted_row_square hZ hW hρp hρ hα hprod hη htest
  rw [Real.sq_sqrt hD] at hb
  have ht (i : ι) : (fun σ => π σ i) =ᵐ[ν.toMeasure] fun σ => τ σ i :=
    condExp_condExp_of_le (report_le_finite p h m) hX
  have he : (∫ σ, rowDistance (ρ σ) (τ σ)^2 ∂ν.toMeasure) =
      ∫ σ, rowDistance (ρ σ) (π σ)^2 ∂ν.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr ht] with σ hσ
    rw [show τ σ = π σ from funext fun i => (hσ i).symm]
  change lpNorm (fun σ => rowDistance (ρ σ) (τ σ)) 2 ν.toMeasure ≤ _
  exact rowDistance_lpNorm_of_square hρ hτ (he.trans_le hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
