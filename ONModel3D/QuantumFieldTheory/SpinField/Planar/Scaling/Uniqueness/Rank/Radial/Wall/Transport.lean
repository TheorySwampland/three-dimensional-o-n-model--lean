module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Window.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Dyadic

/-! Conjugate the quarter-sphere reflection by the dyadic changes
of size. A pair of scales m and n is reduced to a single separation
m + n - 4 with inversion at radius one. -/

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

open Planar.Recovery.Layer.Match.Sphere (rev unit)
open Stress.Multiple.Expansion.Window (width placeTest placeTest_apply kelvin)
open Pulse (mesh)

variable {m n k : ℕ} {e : ℝ} {R : Row}

def turn (Δ : ℝ) (X : Pulse) : Pulse := {X with pair := inverted Δ X.pair}

def amplify (c : ℝ) (R : Row) : Row :=
  { R with rule := fun z => c * R.rule z, continuous := continuous_const.mul R.continuous }

theorem pulse_invert (Δ : ℝ) (X : Pulse) : (pulse X).invert Δ = pulse (turn Δ X) := by
  have he (i : Fin 2 × Fin 2) : kelvin Δ (if i.2 = 0 then X.pair.1 else X.pair.2) =
      (if i.2 = 0 then kelvin Δ X.pair.1 else kelvin Δ X.pair.2) := by split <;> rfl
  simp only [Row.invert,Row.map,pulse,turn,inverted,Function.comp_def,he]

theorem pulse_chain (Δ e : ℝ) (X : Pulse) (m : ℕ) :
    pulse (X.chain Δ e m) = amplify ((mesh m).val^(-e)) ((pulse X).shrink Δ (mesh m)) := by
  have he (i : Fin 2 × Fin 2) :
      placeTest Δ (mesh m) 0 (if i.2 = 0 then X.pair.1 else X.pair.2) =
      (if i.2 = 0 then Pulse.leg Δ (mesh m) X.pair.1 else Pulse.leg Δ (mesh m) X.pair.2) := by
    have h (p : RealTest) : placeTest Δ (mesh m) 0 p = Pulse.leg Δ (mesh m) p := by
      apply SchwartzMap.ext
      intro y
      rw [placeTest_apply,sub_zero]
      rfl
    split <;> exact h _
  simp only [Pulse.chain,Pulse.scale,pulse,amplify,Row.shrink,Row.move,Row.map,
    Function.comp_def,he,mul_assoc]

theorem reflected (hc : Stress.ConformalLaw Q Δ) (hR : R.good) (hk : m+n = k+4) :
    Row.pair Q (R.shrink Δ (mesh m)) (mirror Δ (R.shrink Δ (mesh n))) =
      Row.pair Q (R.shrink Δ (mesh k)) (R.invert Δ) := by
  let s := width four (width four (mesh n))
  have he : width s (mesh m) = mesh k := by
    apply Subtype.ext
    change 4 * (4 * (1/2:ℝ)^n) * (1/2:ℝ)^m = (1/2:ℝ)^k
    rw [show 4 * (4 * (1/2:ℝ)^n) * (1/2:ℝ)^m =
      16 * ((1/2:ℝ)^m * (1/2:ℝ)^n) by ring,← pow_add,hk,pow_add]
    ring
  have ht : width s (width quarter (rev (width four (mesh n)))) = unit := by
    apply Subtype.ext
    change 4 * (4 * (mesh n).val) * (1/4 * (4 * (mesh n).val)⁻¹) = 1
    have hp : 0 < (mesh n).val := (mesh n).property
    field_simp
  rw [Row.pair_move hc (hR.shrink Δ (mesh m)).compact
    (mirror_good (hR.shrink Δ (mesh n)) Δ).compact s 0]
  change Row.pair Q ((R.shrink Δ (mesh m)).shrink Δ s)
    ((mirror Δ (R.shrink Δ (mesh n))).shrink Δ s) = _
  rw [Row.shrink_shrink,he,mirror,Row.shrink_shrink R Δ (mesh n) four,
    Row.shrink_invert hR,Row.shrink_shrink (R.invert Δ),Row.shrink_shrink,ht,Row.shrink_unit]

theorem factors (e : ℝ) (hk : m+n = k+4) :
    (mesh m).val^(-e) * (mesh n).val^(-e) = ((2:ℝ)^e)^4 * (mesh k).val^(-e) := by
  rw [← Real.mul_rpow (mesh m).property.le (mesh n).property.le,
    show (mesh m).val * (mesh n).val = (mesh k).val * ((2:ℝ)^4)⁻¹ by
      change (1/2:ℝ)^m * (1/2:ℝ)^n = (1/2:ℝ)^k * ((2:ℝ)^4)⁻¹
      rw [← pow_add,hk,pow_add,one_div,inv_pow,inv_pow],
    Real.mul_rpow (mesh k).property.le (by positivity),Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^4),inv_inv,
    ← Real.rpow_natCast_mul zero_le_two 4 e, mul_comm ((4:ℕ):ℝ) e,
    Real.rpow_mul_natCast zero_le_two,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
