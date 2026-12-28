module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Local

/-! The two-cut law in the comparison of the wall experiment. Reading the
spin marginal first makes both the subgraph comparison and the exact
site sets independent of the auxiliary bond variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory NonGaussian
open Delete.Bond (Sample)
open Wall (Geometry)
open Thermal.Ring (inner radius)
open Ring.Endpoint (angles spin continuous_spin)
open Ring.Lattice (graph coupling)
open scoped Topology

namespace Delete

variable {B K n : ℕ} {t b : ℝ} {p : Wall.Pair} {v : Belt Sample B K}

/-- Extend the finite spins to the lattice for the magnetic tests.
Only edges internal to the retained box enter those tests. -/
def region (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b) : ProbabilityMeasure (SpinConfiguration 2) :=
  ⟨(angles (graph Λ K R hb)).toMeasure.map (spin Λ),
    (Measure.isProbabilityMeasure_map_iff
      (continuous_spin Λ).measurable.aemeasurable).mpr inferInstance⟩

def doubleLaw (B K n : ℕ) (hb : 0 ≤ b) : ProbabilityMeasure Sample :=
  Bond.law (coupling K (radius B K n) b) (region (cutBox B K n) K (radius B K n) hb)

def observe (p : Wall.Pair) (B K n : ℕ) : Wall.Frame Sample :=
  frame p B K n (miss B K n)

/-- Both the retained and the original graph carry the same weakened
couplings between the endpoints. Restore the exterior before taking
the limit in the volume. -/
theorem pairing_double (hs : v.spin = Prod.fst)
    (hv : v.law n b = law K (radius B K n) b) (hg : Geometry p B K n) (hb : 0 ≤ b) :
    pairing v.spin (doubleLaw B K n hb) (inner B K) n ≤
      pairing v.spin (v.law n b) (inner B K) n := by
  rw [hv, hs, doubleLaw, law, Ring.Lattice.pairing_map measurable_fst (Bond.map_spin _ _),
    Ring.Lattice.pairing_map measurable_fst (Bond.map_spin _ _),
    ← Ring.Lattice.pairing_map (continuous_spin (cutBox B K n)).measurable
      (μ := region (cutBox B K n) K (radius B K n) hb)
      (P := angles (graph (cutBox B K n) K (radius B K n) hb)) rfl]
  exact Ring.Lattice.pairing_subgraph K _ hb (inner_subset hg) (outer_subset hg)
    (Ring.inner_pos hg.collar hg.size) (lt_of_lt_of_le (by decide) hg.fits.outer_steps)

theorem double_colour (hs : v.spin = Prod.fst) (hg : Geometry p B K n) (hb : 0 ≤ b)
    {m : ℝ} (hm : 0 ≤ m) (d : ℝ)
    (hc : Colour.Bound Prod.fst (doubleLaw B K n hb) (Bond.labels (cutBox B K n)) (inner B K) n) :
    m ^ 8 * (doubleLaw B K n hb).toMeasure.real ((observe p B K n).trial v n m d).success ≤
      pairing v.spin (doubleLaw B K n hb) (inner B K) n / 16 := by
  rw [← hs] at hc
  exact colour hs hg hm d hc

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
