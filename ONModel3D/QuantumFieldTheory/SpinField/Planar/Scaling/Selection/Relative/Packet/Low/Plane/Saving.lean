module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Saving
import Mathlib.Tactic.Ring

/-! Sum the centered layer estimates at the exponent of an arbitrary
energy. The spatial tail of the potential controls the series at
every tangential position and every normal cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Filter MeasureTheory Stress
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Reference Meet.Reading
open LocalTest (regular)
open Letter.Packet.Field Letter.Packet.Field.Plane Letter.Packet.Field.Plane.Vertex
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    (v : Model Q Δ m A) (h : Joint Q) {z : space Q Δ} {F : regular v.fixed}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

def Spare (d : ℝ) (z : space Q Δ) (F : regular v.fixed) : Prop :=
  ∃ η > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, ∀ y : Tangent,
    |⟪forecast Q (lift v (error v F L y).val),face v.system h z t 0⟫| ≤
      C * ((t:ℝ)^(-1+η) * ((t:ℝ)^2 + ‖y‖^2)^(1-d-η))

theorem spare_of_layers (hF : F ∈ v.U.Sym v.fixed)
    {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) {k p : ℕ} (hp : 2 ≤ p)
    (hbound : ∀ (t : ℕ), 1 ≤ t → ∀ (L n : ℕ) (y : Tangent),
      |⟪insertion v.system h z (spot t 0 y+midshift) unit,zeroForecast Q (centeredLayer v F L n)⟫| ≤
        B * Orbit.weight k n * lpNorm (centeredLayer v F L n) p ρ *
          ((t:ℝ)^(-1+η) * ((t:ℝ)^2 + ‖y‖^2)^(1-d-η))) :
    Spare v h d z F := by
  let cost (n : ℕ) := 2 * (Orbit.weight (k+1) n * lpNorm (piece F n).val p v.q.toMeasure)
  have hcost : Summable cost := (Orbit.Moment.series v.fixed F (k+1) p hp).mul_left 2
  have hc (n : ℕ) : 0 ≤ cost n :=
    mul_nonneg zero_le_two (mul_nonneg (by unfold Orbit.weight; positivity) lpNorm_nonneg)
  refine ⟨η,hη,B*(∑' n, cost n),mul_nonneg hB (tsum_nonneg hc),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  intro L y
  rw [centered_error_pair,real_inner_comm]
  let Z := insertion v.system h z (spot t 0 y+midshift) unit
  let Ψ := (innerSL ℝ Z).comp (zeroForecast Q)
  let g := fun n => Ψ (centeredLayer v F L n)
  let a := ((t:ℝ)^(-1+η) * ((t:ℝ)^2 + ‖y‖^2)^(1-d-η))
  have ha : 0 ≤ a := by unfold a; positivity
  have hs := Ψ.hasSum (centeredLayer_sum v hF L)
  have hdom (n : ℕ) : ‖g n‖ ≤ (B*a)*cost n := by
    rw [Real.norm_eq_abs]
    have h := hbound t ht L n y
    have hN := (centeredLayer_moment v F L n p (by omega)).2
    have hk : 0 ≤ Orbit.weight k n := by unfold Orbit.weight; positivity
    refine h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (mul_nonneg hB hk)) ha).trans ?_)
    have hn : (n:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_right zero_le_one
    calc
      _ ≤ B * Orbit.weight k n * ((2*((n:ℝ)+1))*lpNorm (piece F n).val p v.q.toMeasure) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn zero_le_two) lpNorm_nonneg)
          (mul_nonneg hB hk)) ha
      _ = _ := by unfold cost Orbit.weight; rw [pow_succ]; ring
  change |Ψ (Annulus.Symmetry.Physical.Translation.shift v.system midshift (lift v (error v F L 0).val))| ≤ B*(∑' n, cost n)*a
  rw [← hs.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans ?_
  refine (hs.summable.norm.tsum_le_tsum hdom (hcost.mul_left _)).trans_eq ?_
  rw [tsum_mul_left]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
