module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Point

/-! The same off-diagonal limit is obtained by moving point
representatives and by shrinking arbitrary pairs of probability bumps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Stress (position)
open FirstZero.Ball (RealWord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {P : FieldLaw 2} {S : LatticeFamily}
  {a : ℕ → Spacing} {ρ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}
  {z : ℕ → Spacing → Spacing} {x : ℕ → Site} {X : Point 2} {D ε : ℝ}

/-- A joint approximation by fixed bumps identifies the limiting
reading and the value of any other approximate identity. -/
theorem limit_of_bumps {v : ℕ → ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ f : Fin 2 → RealTest,
      (∀ i, IsUnitBumpAt (f i) (![0, X] i) δ) →
      ∀ᶠ j in atTop, dist (v j / 2) (RealWord P (fun _ => 0) f) < ε) :
    Tendsto v atTop (𝓝 (kernel P X)) ∧
    ∀ (r : ℕ → ℝ) (f : ℕ → Fin 2 → RealTest), Tendsto r atTop (𝓝 0) →
      (∀ j i, IsUnitBumpAt (f j i) (![0, X] i) (r j)) →
      Tendsto (fun j => RealWord P (fun _ => 0) (f j)) atTop (𝓝 (kernel P X / 2)) := by
  have hv : CauchySeq (fun i => v i / 2) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hc⟩ := h _ (half_pos hε)
    obtain ⟨j, hj⟩ := (Rotation.radius_tendsto.eventually_le_const hδ).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hc _ fun i => (Rotation.probes_bump ![0,X] j i).mono hj)
    refine ⟨N, fun m hm n hn => ?_⟩
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hv
  have hg (r : ℕ → ℝ) (f : ℕ → Fin 2 → RealTest) (hr : Tendsto r atTop (𝓝 0))
      (hf : ∀ j i, IsUnitBumpAt (f j i) (![0, X] i) (r j)) :
      Tendsto (fun j => RealWord P (fun _ => 0) (f j)) atTop (𝓝 w) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hc⟩ := h _ (half_pos hε)
    filter_upwards [hr.eventually_le_const hδ] with j hj
    obtain ⟨i, hi, hi'⟩ := ((hc _ fun k => (hf j k).mono hj).and
      (Metric.tendsto_nhds.mp hw _ (half_pos hε))).exists
    rw [dist_comm] at hi
    exact (dist_triangle _ (v i / 2) _).trans_lt ((add_lt_add hi hi').trans_eq (add_halves ε))
  have he : kernel P X = 2 * w := congrArg (fun t : ℝ => 2 * t)
    (hg _ _ Rotation.radius_tendsto (Rotation.probes_bump ![0,X])).limUnder_eq
  rw [he, mul_div_cancel_left₀ _ two_ne_zero]
  exact ⟨(hw.const_mul 2).congr fun i => mul_div_cancel₀ _ two_ne_zero, hg⟩

theorem moving_limit (hS : IsRawField S) (ha : Vanishing a) (hD : 0 < D)
    (hb : BoxBound ρ a z D) (hl : HasFieldLimit atTop (fun j => law (ρ j) S (z j) (a j)) P)
    (hX : X ≠ 0) (hx : Tendsto (fun i => position (a i) (x i)) atTop (𝓝 X)) :
    Tendsto (fun i => (z i (a i)).val ^ 2 * spinTwoPoint (ρ i) (x i)) atTop (𝓝 (kernel P X)) ∧
    ∀ (r : ℕ → ℝ) (f : ℕ → Fin 2 → RealTest), Tendsto r atTop (𝓝 0) →
      (∀ j i, IsUnitBumpAt (f j i) (![0, X] i) (r j)) →
      Tendsto (fun j => RealWord P (fun _ => 0) (f j)) atTop (𝓝 (kernel P X / 2)) := by
  refine limit_of_bumps fun ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := moving_close hD hX hε
  exact ⟨δ, hδ, hc hS ha hb hl hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
