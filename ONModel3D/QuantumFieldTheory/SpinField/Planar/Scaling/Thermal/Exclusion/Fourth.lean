module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Bound

/-! The prescribed two-colour comparison for the central finite box.
A successful pair of endpoint readings gives eight powers of the
threshold and one fourth-harmonic correlation in the uncut law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Delete
open Thermal.Ring (inner radius)

variable {B K n : ℕ} {p : Wall.Pair} {b : ℝ}

/-- The actual labels of the retained two-colour table satisfy the
fixed-pair comparison. All repeated placements are included. -/
theorem bound (hg : Wall.Geometry p B K n) (hb : 0 ≤ b) :
    Colour.Bound Prod.fst (doubleLaw B K n hb) (Bond.labels (cutBox B K n))
      (inner B K) n :=
  finite K (radius B K n) hb (inner_subset hg) (outer_subset hg)

/-- Apply the colour estimate before restoring the exterior by the
finite-to-infinite spin comparison. -/
theorem event_bound {v : Belt Bond.Sample B K} (hs : v.spin = Prod.fst)
    (hv : v.law n b = Delete.law K (radius B K n) b)
    (hg : Wall.Geometry p B K n) (hb : 0 ≤ b) {m : ℝ} (hm : 0 ≤ m) (d : ℝ) :
    m ^ 8 * (doubleLaw B K n hb).toMeasure.real ((observe p B K n).trial v n m d).success ≤
      pairing v.spin (v.law n b) (inner B K) n / 16 :=
  (double_colour hs hg hb hm d (bound hg hb)).trans
    (div_le_div_of_nonneg_right (pairing_double hs hv hg hb) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
