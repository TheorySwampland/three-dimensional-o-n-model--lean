module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Result

/-! The recovered score is a sum at the very same stopping tickets as the cone weight. In particular no second choice of the old wave or of a spatial word is required. -/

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

def lossRow (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) :
    z.Reading := fun x e q =>
  (∫⁻ ω, z.prior x e ω ∂law) * ∑ b ∈ (z.layer x).panel Λ,
    Marked.total (freeGraph betaChi_pos.le Λ) q e.val.2 b (Margin.fine ν ρ Λ x.val z.s.v)

theorem known_loss (z : Stage Λ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) :
    Known (z.lossRow ν ρ) := by
  intro x e
  exact (Finset.measurable_sum _ fun b _ =>
    Marked.total_measurable G e.val.2 b (f := Margin.fine ν ρ Λ x.val z.s.v)
      Margin.measurable_fine).const_mul _

theorem Ordered.loss_eq (h : z.Ordered) (hK : 17 ≤ z.K) :
    z.loss ν ρ = z.sum (z.lossRow ν ρ) :=
  Finset.sum_congr rfl fun _ _ => h.cut Margin.measurable_fine (fun _ hb => panel_hit hK hb)

theorem Recovered.entrance (h : z.Recovered ν ρ ε) (hz : z.Valid) (hK : 17 ≤ z.K) :
    z.sum (z.lossRow ν ρ) ≤ ENNReal.ofReal (ε*Margin.bulk ν z.s.v) * z.sum z.startRow := by
  rw [← hz.structured.loss_eq hK,← hz.incoming]
  exact h

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
