module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Mirror.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Test.Row.Center

/-! The row space provided by a collection of concentric annuli
is measurable in the exterior true record. Its coefficients may
read the complete finite layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Filter StatisticalMechanics Finset
open Recovery.Cell (information)
open Selection.Letter.Packet.Field.Plane.Vertex (ProbabilityRow predictedRow rowDistance)
open Mirror (finiteFace report)

local notation "Ω" => SpinConfiguration 2

def Fits (ν : ProbabilityMeasure Ω) : Prop :=
  ∃ k : ℕ, ∀ᶠ h : ℕ in atTop, ∀ s : ℕ, h ≤ s → ∀ p : Site, p 0 = 0 →
    ∀ᶠ m : ℕ in atTop, ∀ Y : Finset Site, (∀ y ∈ Y, y 0 ≤ -400*(s:ℤ)) →
    ∀ (ι : Type) [Fintype ι] (A : Ω → ι → ℝ), Measurable[information (Y : Set Site)] A →
    (∀ σ, ProbabilityRow (A σ)) →
    let n := Nat.log 32 (s/h)
    let ρ := predictedRow ν.toMeasure (finiteFace m) A
    ∃ (W : Ω → Fin (n*k) → ι → ℝ) (α : Ω → Fin (n*k) → ℝ),
      Measurable[report p h m] W ∧
      (∀ j, Integrable (fun σ => α σ j) ν.toMeasure) ∧
      (∀ j i, Integrable (fun σ => α σ j * W σ j i) ν.toMeasure) ∧
      (∫ σ, rowDistance (ρ σ) (fun i => ∑ j, α σ j * W σ j i) ∂ν.toMeasure) ≤
        (1/(32:ℝ)^4)^n

theorem row_loss {ι : Type} [Fintype ι] {ν : ProbabilityMeasure Ω}
    {m : ℕ} {Y b : Ω → ι → ℝ} {r : Ω → ℝ}
    (hy : ∀ σ, ProbabilityRow (Y σ))
    (hi : ∀ i, Integrable (fun σ => r σ * Y σ i) ν.toMeasure)
    (he : ∀ i, (fun σ => predictedRow ν.toMeasure (finiteFace m) Y σ i - b σ i) =ᵐ[ν.toMeasure]
      ν.toMeasure[(fun σ => r σ * Y σ i) | (finiteFace m)]) :
    (∫ σ, rowDistance (predictedRow ν.toMeasure (finiteFace m) Y σ) (b σ) ∂ν.toMeasure) ≤
      ∫ σ, |r σ| ∂ν.toMeasure := by
  let e (i : ι) (σ : Ω) := r σ * Y σ i
  let a (i : ι) := ν.toMeasure[e i | (finiteFace m)]
  have heq : (fun σ => rowDistance (predictedRow ν.toMeasure (finiteFace m) Y σ) (b σ)) =ᵐ[ν.toMeasure]
      fun σ => ∑ i, |a i σ| := by
    filter_upwards [ae_all_iff.mpr he] with σ hσ
    exact sum_congr rfl fun i _ => congrArg abs (hσ i)
  have hs (σ : Ω) : (∑ i, |e i σ|) = |r σ| := by
    simp only [e,abs_mul,fun i => abs_of_nonneg ((hy σ).1 i),← mul_sum,(hy σ).2,mul_one]
  rw [integral_congr_ae heq,integral_finsetSum _ (fun _ _ => integrable_condExp.abs)]
  refine (sum_le_sum fun i _ => integral_abs_condExp_le (μ := ν.toMeasure) (m := (finiteFace m)) (e i)).trans ?_
  rw [← integral_finsetSum _ (fun i _ => (hi i).abs)]
  exact le_of_eq (integral_congr_ae (.of_forall hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
