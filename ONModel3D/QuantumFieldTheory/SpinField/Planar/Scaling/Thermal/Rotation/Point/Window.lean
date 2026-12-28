module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Variation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Point

/-! Centre the two windows at zero and the desired displacement.
The exact finite-mesh masses must be kept in the comparison since the
field multiplier and the temperature may both change between rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Stress (position)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

open Stress.Fixed.Construction.Magnetic (average mass_limit)

theorem moving_close {D ε : ℝ} {X : Point 2} (hD : 0 < D) (hX : X ≠ 0) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {P : FieldLaw 2} {S : LatticeFamily}
      {a : ℕ → Spacing} {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
      {z : ℕ → Spacing → Spacing} {x : ℕ → Site},
      IsRawField S → Vanishing a → BoxBound ρ a z D →
      HasFieldLimit atTop (fun i => law (ρ i) S (z i) (a i)) P →
      Tendsto (fun i => position (a i) (x i)) atTop (𝓝 X) →
      ∀ f : Fin 2 → RealTest, (∀ i, IsUnitBumpAt (f i) (![0, X] i) δ) →
      ∀ᶠ i in atTop, dist ((z i (a i)).val ^ 2 * spinTwoPoint (ρ i) (x i) / 2)
        (RealWord P (fun _ => 0) f) < ε := by
  obtain ⟨δ, hδ, hu⟩ := uniform_near hD hX hε
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro P S a ρ z x hS ha hb hl hx f hf
  let B (i : ℕ) := ∏ l, gridMass (a i) (f l)
  let W (i : ℕ) := RealWord (law (ρ i) S (z i) (a i)) (fun _ => 0) f / B i
  have hm : Tendsto B atTop (𝓝 1) := mass_limit ha hf
  have hw : Tendsto W atTop (𝓝 (RealWord P (fun _ => 0) f)) := by
    simpa only [div_one] using!
      (hl.2 2 (fun i => componentTest 0 (f i))).2.2.div hm one_ne_zero
  filter_upwards [hu ha hb hx, hb, hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp hw _ (half_pos hε)] with i hi hi' hp hd
  obtain ⟨h, _⟩ := hi'
  have hc : dist ((z i (a i)).val ^ 2 * spinTwoPoint (ρ i) (x i) / 2) (W i) ≤ ε / 2 := by
    rw [dist_comm, Real.dist_eq, div_sub' hp.ne', mul_comm (B i), abs_div, abs_of_pos hp]
    refine (div_le_iff₀ hp).mpr
      (average (ρ i) hS (z i) (a i) (fun _ : Fin 2 => 0) hf fun v hv => ?_)
    have he : spinMoment (ρ i) (fun _ : Fin 2 => 0) v =
        spinTwoPoint (ρ i) (v 1 - v 0) / 2 := by
      simp only [spinMoment, Fin.prod_univ_two, h.symmetric.coordinate_pair h.reflected.stationary]
      norm_num
    erw [he, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hi _ (near_difference v hv)) zero_le_two
  exact (dist_triangle _ (W i) _).trans_lt
    ((add_lt_add_of_le_of_lt hc hd).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
