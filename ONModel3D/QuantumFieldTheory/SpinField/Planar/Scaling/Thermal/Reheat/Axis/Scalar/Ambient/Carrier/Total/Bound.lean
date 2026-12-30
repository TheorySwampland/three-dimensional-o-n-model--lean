module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Read
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Limit.Bound

/-! Thin thermal slabs converge in fourth mean, uniformly bounded at fixed spatial width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Letter Traces)
open Selection.Letter.Packet.Field.Annulus (move)
open Recovery.Plane (future)
open scoped Topology ENNReal InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    (hS : IsRawField S) (hQ : Q ∈ family S) {hm : RepresentsMoments Q M}

open Equator.Rigid.Special.Axis.MagneticNet (slabObservation slabObservation_move slabOrigin mixedKernel
  eighth_norm_eq fourth_limit_of_eighth_bound)

include hS hQ

theorem eighth (T : Traces hm) (i : Fin 2) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n t y, MemLp (slabObservation i n k t y) 8 Q.toMeasure ∧
      eLpNorm (slabObservation i n k t y) 8 Q.toMeasure ≤ C := by
  obtain ⟨R,hR⟩ := Surface.Lift.placed_square_bound hS hQ hm
    (fun _ : Fin 4 => i) (fun _ => 0) (fun _ => Transfer.chartSmooth k 0)
    (fun _ => Transfer.chartCompact k 0) (fun _ x => Margin.spatialWindow_nonneg k _)
    (Y := fun _ => T.vector 0 k 0) (fun _ => T.reference k 0)
  let B (n : ℕ) (ω : Field 2) := ω (componentTest (N := 2) i (mixedKernel n k))
  have hB (n : ℕ) : Integrable (fun ω => (B n ω)^8) Q.toMeasure ∧
      (∫ ω, (B n ω)^8 ∂Q.toMeasure) ≤ R := by
    simpa only [slabOrigin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      show 4 * 2 = 8 by decide, B] using hR n
  have hmem (n : ℕ) : MemLp (B n) 8 Q.toMeasure := by
    refine (integrable_norm_rpow_iff (continuous_eval_const _).aestronglyMeasurable
      (by norm_num) (by norm_num)).mp ?_
    simpa only [ENNReal.toReal_ofNat, eighth_norm_eq] using (hB n).1
  refine ⟨ENNReal.ofReal (R ^ ((8 : ℝ)⁻¹)), ENNReal.ofReal_ne_top, fun n t y => ?_⟩
  let hshift := Surface.stationary hS hQ (Reading.event.symm (t,Transfer.swap y))
  rw [slabObservation_move, eLpNorm_comp_measurePreserving (hmem n).aestronglyMeasurable hshift]
  refine ⟨(hmem n).comp_measurePreserving hshift, ?_⟩
  rw [(hmem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, eighth_norm_eq]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun ω => (show Even (8 : ℕ) from by decide).pow_nonneg (B n ω))
    (hB n).2 (by positivity))

theorem fourth (T : Traces hm) (i : Fin 2) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n t y, MemLp (slabObservation i n k t y) 4 Q.toMeasure ∧
      eLpNorm (slabObservation i n k t y) 4 Q.toMeasure ≤ C := by
  obtain ⟨C,hC,hb⟩ := eighth hS hQ T i k
  refine ⟨C,hC,fun n t y => ?_⟩
  have h := hb n t y
  exact ⟨h.1.mono_exponent (by norm_num),
    (eLpNorm_le_eLpNorm_of_exponent_le (show (4 : ℝ≥0∞) ≤ 8 by norm_num)).trans h.2⟩

theorem fourth_limit (T : Traces hm)
    (i : Fin 2) (k : ℕ) (t : ℝ) (y : Plane) :
    let X (ω : Field 2) := T.read i k y (move (Pi.single 0 t) ω)
    (∀ n, MemLp (slabObservation i n k t y) 4 Q.toMeasure) ∧ MemLp X 8 Q.toMeasure ∧
      Tendsto (fun n => eLpNorm (slabObservation i n k t y - X) 4 Q.toMeasure) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨C,hC,hb⟩ := eighth hS hQ T i k
  have hmeas := Surface.Lift.placed_inMeasure hS hQ hm i t
    (T.limit i k y) (T.real i k y)
  exact ⟨fun n => (hb n t y).1.mono_exponent (by norm_num),
    fourth_limit_of_eighth_bound hC (fun n => (hb n t y).1.aestronglyMeasurable)
      (fun n => (hb n t y).2) hmeas⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total
end
