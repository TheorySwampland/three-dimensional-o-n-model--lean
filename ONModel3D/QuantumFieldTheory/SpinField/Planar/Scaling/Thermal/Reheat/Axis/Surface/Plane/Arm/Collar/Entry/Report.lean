module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Report
import Mathlib.Tactic.Linarith

/-! Two projected densities and the conditional information budget
control all bounded remote tests of each thermal observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open MeasureTheory StatisticalMechanics Critical
open Equator.Plane.Bridge (Config)
open Recovery.Cell (information)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open Recovery.Relay.Label (decode decode_unit centered)
open Equator.Window.Ramp (Panel truth)
open UniqueCFT.Entropy (cmi)

open Equator.Contact.Outer.Entry (Estimate)

variable {β : ℝ} {ν : ProbabilityMeasure Config} {d X : ℝ} {P Y Z : Finset Site}
    {U : Panel} {A B : Set Site} {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {u : Config → I} {v : Config → J} {K H : Config × Config → ℝ}

theorem spin_estimate (hν : IsFreeBoundaryState β ν)
    (hYP : Disjoint Y P) (hYZ : Disjoint Y Z)
    (hSupport : (U.support : Set Site) ⊆ A ∪ B)
    (hu : Measurable[information A] u) (hv : Measurable[information B] v)
    (hJK : Joint ν.toMeasure (information A) (information (B ∪ ↑(P ∪ Z))) K)
    (hJH : Joint ν.toMeasure (information B) (information (A ∪ ↑(P ∪ Z))) H)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hc : cmi (Equator.Window.Ramp.White.H ν X) (truth Y) (truth Z ∪ U.read) (truth P) ≤ d^2/8)
    (hk : (∫ q, |K q - project ν.toMeasure u K q| ∂ν.toMeasure.prod ν.toMeasure) ≤ d)
    (hh : (∫ q, |H q - project ν.toMeasure v H q| ∂ν.toMeasure.prod ν.toMeasure) ≤ d) :
    Estimate ν (information (↑(P ∪ Z) : Set Site)) (information Z) (information Y)
      (fun x => (u x,v x)) d := by
  intro N f hf hscore T _ _ _ g F hg hF hb
  let L := MeasurableSpace.comap f inferInstance ⊔ information (Z : Set Site)
  let _ : MeasurableSpace Config := MeasurableSpace.pi
  let p (k : I × J) (x : Config) := decode N (f x k)
  have hp (k) : Measurable[L] (p k) :=
    (measurable_of_countable (fun y : I × J → Fin (N+1) => decode N (y k))).comp
      ((comap_measurable f).mono le_sup_left le_rfl)
  have hpb (k x) : |p k x| ≤ 1 :=
    (abs_of_nonneg (decode_unit N _).1).trans_le (decode_unit N _).2
  have hL : L ≤ information (↑(P ∪ Z) : Set Site) := by
    refine sup_le hf.comap_le ?_
    rw [Recovery.Cell.information_eq, Recovery.Cell.information_eq]
    exact CenterPlane.observed_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have hgy : DependsOn g (Y : Set Site) := by
    apply CenterPlane.dependsOn_of_observed
    rw [← Recovery.Cell.information_eq]
    exact hg
  have h := spin_two_box_approximate hν hYP hYZ hSupport hu hv hJK hJH
    hd hd' hc le_sup_right hL hp hpb (hg.mono (Recovery.Cell.information_le _) le_rfl) hgy hF hb
  exact h.trans ((add_le_add le_rfl (add_le_add (add_le_add hk hh) hscore)).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
