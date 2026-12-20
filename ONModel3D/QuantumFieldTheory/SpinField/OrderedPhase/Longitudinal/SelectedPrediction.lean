module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SiteComparison
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellPrediction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.HighResponse
import Mathlib.Tactic.Positivity

/-! The selected-state comparison in longitudinal-zero/proof.md, lines 84–93.
For each record the scaled signed coefficients are deterministic. The center
is chosen separately for each record, with the same law at all sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Critical.Charge (Residual)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {u v z : Residual i j} {c d t : ℝ} {F : ℝ → ℝ}

theorem cellComparison_selected (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hν : Face.IsMaximal β u.val ν) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d) (hF : IsRecordResponse F)
    (ht : 0 < t) {n : ℕ} (hR : t < (2 : ℝ)^n) (l : ℝ) :
    Sparse.CellComparison ν (fun s => F (c * s.val u.val + d * s.val v.val))
      (fun s => d * s.val u.val - c * s.val v.val) (fun s => s.val z.val) t l n := by
  have hp : t^2 / ((2 : ℝ)^n)^2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity)).mpr ((sq_lt_sq₀ ht.le (ht.trans hR).le).mpr hR)⟩
  let b (ω : Sparse.Cell n → Sparse.Record) (k : Sparse.Cell n) :=
    ((2 : ℝ)^n)^(-(5 : ℝ)/2) * Sparse.signedWeight (t^2 / ((2 : ℝ)^n)^2) l (ω k)
  choose a ha using fun ω => variance_sites_weighted hij hN hβ hν huv huz hvz hcd hd
    (Sparse.site n) (Sparse.site_injective n) hF ω hp (b ω)
  refine ⟨a,fun ω => ?_⟩
  simpa only [Sparse.cellWeight, Sparse.cellEstimate, b, Finset.mul_sum, mul_assoc] using ha ω

theorem eventually_cellComparison_selected (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (hν : Face.IsMaximal β u.val ν) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d) (hF : IsRecordResponse F) (ht : 0 < t) (l : ℝ) :
    ∀ᶠ n in atTop, Sparse.CellComparison ν (fun s => F (c * s.val u.val + d * s.val v.val))
      (fun s => d * s.val u.val - c * s.val v.val) (fun s => s.val z.val) t l n := by
  filter_upwards [Sparse.tendsto_dyadic_side.eventually (eventually_gt_atTop t)] with n hn
  exact cellComparison_selected hij hN hβ hν huv huz hvz hcd hd hF ht hn l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
