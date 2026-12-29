module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Decode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.SpinApproximate
import Mathlib.Tactic.Linarith

/-! A report in two separated boxes controls every finite remote reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open MeasureTheory StatisticalMechanics Critical
open Plane.Bridge (Config)
open Recovery.Cell (information)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open Recovery.Relay.Label (decode decode_unit centered)
open Window.Ramp (Panel truth)
open UniqueCFT.Entropy (cmi)
open NonGaussian (betaChi)

def Estimate {K : Type} [Fintype K] (ν : ProbabilityMeasure Config)
    (D Z Y : MeasurableSpace Config) (b : Config → K) (η : ℝ) : Prop :=
  letI : MeasurableSpace Config := MeasurableSpace.pi
  ∀ (N : ℕ) (f : Config → K → Fin (N+1)), Measurable[D] f →
    (∑ k, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure D b k x - decode N (f x k)| ∂ν.toMeasure)
      ≤ η + η →
    ∀ {T : Type} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
      {g : Config → T} {F : T → Config → ℝ},
      Measurable[Y] g → (∀ i, Measurable[D] (F i)) → (∀ i x, 0 ≤ F i x ∧ F i x ≤ 1) →
      |∫ x, centered ν.toMeasure (MeasurableSpace.comap f inferInstance ⊔ Z) (F (g x)) x
        ∂ν.toMeasure| ≤ 5*η

variable {ν : ProbabilityMeasure Config} {d X : ℝ} {P Y Z : Finset Site}
    {U : Panel} {A B : Set Site} {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {u : Config → I} {v : Config → J} {K H : Config × Config → ℝ}

theorem spin_estimate (hν : IsFreeBoundaryState betaChi ν)
    (hYP : Disjoint Y P) (hYZ : Disjoint Y Z)
    (hSupport : (U.support : Set Site) ⊆ A ∪ B)
    (hu : Measurable[information A] u) (hv : Measurable[information B] v)
    (hJK : Joint ν.toMeasure (information A) (information (B ∪ ↑(P ∪ Z))) K)
    (hJH : Joint ν.toMeasure (information B) (information (A ∪ ↑(P ∪ Z))) H)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hc : cmi (Window.Ramp.White.H ν X) (truth Y) (truth Z ∪ U.read) (truth P) ≤ d^2/8)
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
  have h := Recovery.Relay.Label.spin_two_box_approximate hν hYP hYZ hSupport hu hv hJK hJH
    hd hd' hc le_sup_right hL hp hpb (hg.mono (Recovery.Cell.information_le _) le_rfl) hgy hF hb
  exact h.trans ((add_le_add le_rfl (add_le_add (add_le_add hk hh) hscore)).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
