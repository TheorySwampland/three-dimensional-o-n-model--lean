module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Array

/-! When a short template has one step, the right inverse
obtained from the marked kernel is exactly one plus the sampled
period. The full letter period is its prescribed power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic

open Letter.Period Filter
open Change (array power power_analytic)
open scoped Matrix Topology

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} (d : s.PeriodData)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    {w : Wide} {x : (Fin r → ℝ) → Table.Map F.Tone}
    (hf : F.long = 1) (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o w.width)

private theorem unique {R : Type} [CommRing R] {P A T : Matrix (Fin r) (Fin r) R}
    (hp : (1+P)*A = 1) (ht : A*T = 1) : 1+P = T :=
  left_inv_eq_right_inv hp ht

include d hf hx h₀ in
theorem period {T : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    (ht : array Z M (power s w ∘ x) * T = 1) :
    1 + array Z M ((s.equationAt w).period ∘ x) = T := by
  let P := (s.equationAt w).period ∘ x
  have hp : AnalyticAt ℝ P 0 := (s.equationAt w).period_analytic.comp_of_eq hx h₀
  have hu : IsUnit ((1 : (Fin r → ℝ) →L[ℝ] Fin r → ℝ) + P 0) := by
    rw [show P 0 = (s.equationAt w).period (x 0) from rfl,h₀,d.period_zero,add_zero]
    exact isUnit_one
  have h : AnalyticAt ℝ (fun z => 1 + P z) 0 := analyticAt_const.add hp
  refine unique (R := Separated.Quotient Z M) ?_ ht
  have he := plus Z M (analyticAt_const (v := (1 : (Fin r → ℝ) →L[ℝ] Fin r → ℝ))) hp
  rw [identity] at he
  rw [← he,← compose Z M h ((power_analytic w d).comp_of_eq hx h₀),← identity Z M]
  apply agree
  filter_upwards [h.continuousAt.eventually (Units.isOpen.mem_nhds hu)] with z hz
  rw [Function.comp_apply,power,carry,hf,pow_one]
  exact Ring.mul_inverse_cancel _ hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Cubic
