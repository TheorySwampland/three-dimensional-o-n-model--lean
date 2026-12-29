module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Pairing

/-! Two independent widths of the projected pulse have one dyadic
response. The fourth power compensates exactly for the physical
radius used by the exterior prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Collision (HasProducts)
open Thermal.Infrared.Correlation (one)
open Planar.Recovery.Layer.Match.Sphere (Positive)
open Pulse (mesh)

variable {X : Pulse} {m n k : ℕ} {e : ℝ}

theorem pair_amplify (Q : FieldLaw 2) (a b : ℝ) (R T : Row) :
    Row.pair Q (amplify a R) (amplify b T) = a*b * Row.pair Q R T := by
  rw [Row.pair,Row.pair,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change a * R.apply ω * (b * T.apply ω) = _
  ring

theorem fold (hc : Stress.ConformalLaw Q Δ) (hg : (pulse X).good) (hk : m+n = k+4) (e : ℝ) :
    Row.pair Q (pulse (X.chain Δ e m)) (mirror Δ (pulse (X.chain Δ e n))) =
      ((2:ℝ)^e)^4 * Row.pair Q (pulse (X.chain Δ e k)) (pulse (turn Δ X)) := by
  rw [pulse_chain,pulse_chain,pulse_chain]
  have ha (c : ℝ) (R : Row) : mirror Δ (amplify c R) = amplify c (mirror Δ R) := rfl
  have hb (c : ℝ) (R T : Row) : Row.pair Q (amplify c R) T = c * Row.pair Q R T := by
    rw [Row.pair,Row.pair,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_assoc c (R.apply ω) (T.apply ω))
  rw [ha,pair_amplify,reflected hc hg hk,pulse_invert,factors _ hk,hb,mul_assoc]

theorem small (hb : 0 < b) (hb' : b < 1/8) (m : ℕ) :
    0 < (mesh m).val * b ∧ (mesh m).val * b < 1/8 :=
  ⟨mul_pos (mesh m).property hb,
    (mul_le_of_le_one_left hb.le (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hb'⟩

theorem dyadic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hX : X.supported b) (ha : X.pair.Admissible) (hb : 0 < b) (hb' : b < 1/8)
    (hx : X.center = ∫ ω, X.pair.read ω ∂Q.toMeasure) (hQ : HasProducts Q)
    (e : ℝ) (hk : m+n = k+4) :
    ⟪Outer.predict (1/4) ((X.chain Δ e m).value hQ),
      Outer.predict (1/4) ((X.chain Δ e n).value hQ)⟫_ℝ =
      ((2:ℝ)^e)^4 * (X.gain * X.gain *
        (one Q Δ (inverted Δ X.pair) X.pair k / Thermal.Reheat.Reconstruction.Moment.weight e k)) := by
  have hg := interior_good (pulse_supported hX ha hb hb').1
  have hh (i : ℕ) : (X.chain Δ e i).supported ((mesh i).val * b) :=
    X.scale_support Δ e _ hX
  have hi (i : ℕ) : (X.chain Δ e i).pair.Admissible := X.scaled Δ e _ ha
  rw [prediction_pair hν hS hf h hs hp hc (hh m) (hi m) (small hb hb' m).1 (small hb hb' m).2
    (hh n) (hi n) (small hb hb' n).1 (small hb hb' n).2,fold hc hg hk,
    ← (value_row (X.chain Δ e k) hQ).inner (value_row (turn Δ X) hQ),
    Outer.chain_pair hs hQ X _ hx e k]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
