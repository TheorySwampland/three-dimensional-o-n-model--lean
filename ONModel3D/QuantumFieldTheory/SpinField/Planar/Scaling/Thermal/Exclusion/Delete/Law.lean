module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate

/-! The actual annular law with both sets of bond variables. It is a
single law for the magnetic windows, the wall readings and the two
protected local events. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian
open Ring.Lattice (state coupling)
open Thermal.Ring (radius)
open Bond (Sample)
open scoped ENNReal

variable {B K R : ℕ} {b D d : ℝ} {E : Bool → Set Sample} {M : Bool × Bool → Set Sample}

def law (K R : ℕ) (b : ℝ) : ProbabilityMeasure Sample :=
  Bond.law (coupling K R b) (state K R b)

theorem critical_law (K R : ℕ) :
    law K R betaChi = Bond.law (fun _ => betaChi) (XY.freeState betaChi) := by
  have h : coupling K R betaChi = fun _ => betaChi := by
    funext e
    simp [coupling]
  rw [law, h, Ring.Lattice.state_critical]

/-- The spin marginal of this belt is the finite exponential tilt at
the temperature of the annulus. -/
def belt (hB : 8 < B) (hK : 256 ≤ K) {p C : ℝ} (hp : 0 < p)
    (hreg : ∀ r, Charge.Regular (boxSum (XY.freeState betaChi)) p C r)
    (ht : Current.BoundedTwist) : Belt Sample B K :=
  Ring.Lattice.belt hB hK hp hreg (Ring.Lattice.transfer_of_boundedTwist ht).choose_spec.1
    ((Ring.Lattice.transfer_of_boundedTwist ht).choose_spec.2 K (by omega))
    (s := Prod.fst) measurable_fst (fun n => law K (radius B K n))
    (fun _ _ _ => Bond.map_spin _ _)

/-- Construct the protected record used by `Cut.of_record` without
assuming a density inequality or agreement of conditional probabilities. -/
def Dominates.wallRecord (h : Dominates K R b D) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (a : Trial Sample) (hm : ∀ e, Measurable (a.wall e))
    (hd : ∀ e, DependsOn (a.wall e) (ends K R))
    (he : ∀ e, Bond.Local (ends K R) (a.endpoint e)) :
    Record ℝ≥0∞ (law K R betaChi).toMeasure (law K R b).toMeasure a.good
      (fun ω => ENNReal.ofReal (a.wall false ω.1 * a.wall true ω.1)) D := by
  have hg : Bond.Local (ends K R) a.good := (he false).inter (he true)
  have hc : (law K R betaChi).toMeasure =
      (state K R betaChi).toMeasure.bind (Bond.kernel (fun _ => betaChi)) := by
    rw [critical_law, Ring.Lattice.state_critical]
    rfl
  exact h.record measurable_fst hc rfl (Bond.keeps _) (Bond.keeps (coupling K R b))
    a hm hd hg.measurable (hg.unchanged hK hR b) (hg.depends _)

/-- Fl12's weighted local event comparison for genuine wall predictions.
The normalization of either wall can depend on the lattice length. -/
theorem Dominates.deletion (h : Dominates K R b D) (hD : 0 ≤ D)
    (hK : 1 ≤ K) (hR : 1 ≤ R) (p : Wall.Pair)
    (hd : ∀ e, DependsOn ((p.trial B K d E M).wall e) (ends K R))
    (he : ∀ e, Bond.Local (ends K R) (E e)) :
    let a := p.trial B K d E M
    (a.tilt Prod.fst (law K R betaChi)).real a.good ≤
      D * (a.tilt Prod.fst (law K R b)).real a.good := by
  exact (p.trial B K d E M).deletion_of_record Prod.fst _ _ hD
    (p.finite measurable_fst _) (h.wallRecord hK hR _ p.measurable hd he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
