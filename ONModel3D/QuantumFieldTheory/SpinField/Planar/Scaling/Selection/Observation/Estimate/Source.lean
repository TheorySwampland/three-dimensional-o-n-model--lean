module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Loss

/-! A fixed speed bound using only wall predictions for the tensor
chosen at the observation time and the difference of two tensors at
relative radii. The common wall signal emerges after the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Speed (spacing error exponential)
open Equator.Peak.Wall (terminal)

/-- Comparing two meshes before the scale change. -/
def changeError (α d ε B ξ t : ℝ) : ℝ :=
  reportScale α d (terminal t) ^ ε * error ξ t ^ (-B)

/-- The spacing and smoothing errors before the scale change. -/
def testError (α d A B ξ γ t : ℝ) : ℝ :=
  (spacing t).val * reportScale α d (terminal t) ^ (-A) * error ξ t ^ (-B) + error ξ t ^ γ

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {U : ℝ → Raw} {t₀ α d ε A B β ξ γ κ τ η L C K : ℝ}

theorem testError_le (α d A B ξ γ t ε : ℝ) :
    testError α d A B ξ γ t ≤ loss α d ε A B ξ γ t := by
  rw [loss, testError]
  have hm := reportScale_pos α d (terminal t)
  have he := Speed.error_pos ξ t
  exact add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl

/-- Only the active levels require a comparison. In particular, the two
wall radii need not stay within a fixed ratio along the trajectory. -/
theorem bound_of_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hη : 0 ≤ η) (hκ : η < κ) (hτ : 0 < τ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hα : 0 < α) (hd : 0 < d) (hε : 0 < ε) (hA : 0 < A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hξ : 0 < ξ) (hδ : ξ < 1 / 200 * (α / 20) * d) (hδ₁ : 1 / 200 * (α / 20) * d < 1)
    (hβξ : β < ξ) (hK : ∀ t ≥ t₀, signal U t ≤ K)
    (hv : ∀ s ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => U s σ i j))
    (hU : ∀ᶠ t in atTop, ∃ r D, Construction.Mesh.Local ν (U t) r D)
    (h : ∀ᶠ t in atTop, ∃ P : Partition (spacing t),
      (∀ k ∈ P.levels, ∀ s ≥ t₀, |s - t| ≤ k * τ + L →
        price (U t - U s) s ≤ changeError α d ε B ξ t) ∧
      P.Controls ν (U t) i.l i.f (price (U t)) t₀ t κ τ L C (testError α d A B ξ γ t) ∧
      P.Controls ν (U t) (fun _ => 0) (fun _ : Fin 2 => p) (price (U t))
        t₀ t κ τ L C (testError α d A B ξ γ t)) :
    Speed.Bound (exponential (signal U) t₀ η) β
      (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  refine bound_of_stress hν hS hp i hη hκ hτ hL hC hK ((hβξ.trans hδ).trans hδ₁).le
    hβξ (half_pos hγ) hU ?_
  filter_upwards [h, hU, loss_le hα hd hε hA hB hξ hδ hδ₁ hγ] with t ht hu he
  obtain ⟨P, hchange, hf, hg⟩ := ht
  obtain ⟨r, D, hm⟩ := hu
  have ht' := (testError_le α d A B ξ γ t ε).trans he
  have hc (k) (hk : k ∈ P.levels) (s) (hs : t₀ ≤ s) (hdist : |s - t| ≤ k * τ + L) :
      price (U t - U s) s + testError α d A B ξ γ t ≤ error ξ t ^ (γ / 2) := by
    refine (add_le_add (hchange k hk s hs hdist) le_rfl).trans (le_trans (le_of_eq ?_) he)
    simp only [loss, changeError, testError, add_assoc]
  exact ⟨P, hf.wall hν hC ht' hm.measurable hv hc, hg.wall hν hC ht' hm.measurable hv hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end
