module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Isometry.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Discrete
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Digit
import Mathlib.Tactic.FinCases

/-! The symmetry sends finite digit readings to the corresponding reflected
or exchanged readings, and preserves discrete preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip

open MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light.Plane (family FiniteReading Discrete)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (f : Flip)
    (hν : IsFreeBoundaryState betaChi ν)

private theorem site_bound (x : Sweep.Site) {L : ℝ} (hx : ∀ i, |(x i : ℝ)| ≤ L) (i : Fin 2) :
    |(f.site x i : ℝ)| ≤ L := by
  cases f <;> fin_cases i
  · exact hx 1
  · exact hx 0
  · exact hx 0
  · change |((-(x 1) : ℤ) : ℝ)| ≤ L
    simpa only [Int.cast_neg, abs_neg] using hx 1

def reading (T : operators (family ν)) : operators (family ν) :=
  ⟨fun i => (f.rows hν).val i * T.val i * (f.rows hν).val i, by
    obtain ⟨K, hK⟩ := T.property
    refine ⟨K, fun i => ?_⟩
    let A := (f.rows hν).val i
    have hA : ‖A‖ ≤ 1 := f.row_bound hν
    exact (norm_mul_le (A * T.val i) A).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hA).trans
        ((norm_mul_le A (T.val i)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (hK i))))⟩

theorem reading_finite {t : ℕ → ℝ} {T : operators (family ν)} (hT : FiniteReading hν t T) :
    FiniteReading hν t (f.reading hν T) := by
  obtain ⟨R, K, hR, hK, hs⟩ := hT
  refine ⟨R, K, hR, hK, fun i => ?_⟩
  obtain ⟨B, hB, hfixed⟩ := hs i
  refine ⟨B.map f.site.toEmbedding, ?_, f.fixed_digit hν hfixed⟩
  intro x hx j
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact f.site_bound y (hB y hy) j

private theorem ride_insert (T : operators (family ν)) (ξ : sections (family ν)) :
    f.ride hν (act T ξ) = act (f.reading hν T) (f.ride hν ξ) := by
  apply Subtype.ext
  funext i
  change f.unitary hν (T.val i (ξ.val i)) =
    f.unitary hν (T.val i (f.unitary hν (f.unitary hν (ξ.val i))))
  rw [f.twice]

theorem ride_discrete {t : ℕ → ℝ} {ξ : sections (family ν)} (hξ : Discrete hν t ξ) :
    Discrete hν t (f.ride hν ξ) := by
  induction hξ with
  | vacuum =>
    rw [ride_vacuum]
    exact .vacuum
  | delay _ hs ih =>
    rw [ride_heat]
    exact .delay ih hs
  | insert _ hs hT ih =>
    rw [ride_heat, ride_insert]
    exact .insert ih hs (f.reading_finite hν hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip
end
