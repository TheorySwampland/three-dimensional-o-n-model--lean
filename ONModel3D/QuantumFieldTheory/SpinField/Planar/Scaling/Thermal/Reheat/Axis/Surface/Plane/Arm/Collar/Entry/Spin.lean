module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Spin

/-! An approximation to the two-box forecast suffices to control a
selected centered observable on the thermal spin law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Finset MeasureTheory StatisticalMechanics Critical NonGaussian
open Scaling.Equator.Window Ramp
open Recovery.Cell (information)
open Recovery.Relay.Label (spin_information_union cmi_extend_base centered centered_measurable
  centered_bound forecast planeWeight planeWeight_measurable planeWeight_local planeWeight_nonneg
  planeWeight_sum merge measurable_merge merge_diag two_box_approximate)

open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open UniqueCFT.Entropy (cmi)
local notation "Ω" => SpinConfiguration 2

variable {β : ℝ} {L : MeasurableSpace Ω} {ν : @ProbabilityMeasure Ω MeasurableSpace.pi}
    {X d : ℝ} {P Y Z : Finset Site}
    {U : Panel} {A B : Set Site} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace T]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] [MeasurableSingletonClass T]
    {u : Ω → I} {v : Ω → J} {K H : Ω × Ω → ℝ} {p : I × J → Ω → ℝ}
    {g : Ω → T} {F : T → Ω → ℝ}

local notation "μspin" => @ProbabilityMeasure.toMeasure Ω MeasurableSpace.pi ν

theorem spin_two_box_approximate (hν : IsFreeBoundaryState β ν)
    (hYP : Disjoint Y P) (hYZ : Disjoint Y Z)
    (hSupport : (U.support : Set Site) ⊆ A ∪ B)
    (hu : Measurable[information A] u) (hv : Measurable[information B] v)
    (hJK : Joint (m := MeasurableSpace.pi) μspin (information A) (information (B ∪ ↑(P ∪ Z))) K)
    (hJH : Joint (m := MeasurableSpace.pi) μspin (information B) (information (A ∪ ↑(P ∪ Z))) H)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hc : cmi (White.H ν X) (truth Y) (truth Z ∪ U.read) (truth P) ≤ d^2/8)
    (hZ : information (Z : Set Site) ≤ L) (hL : L ≤ information (↑(P ∪ Z) : Set Site))
    (hp : ∀ k, Measurable[L] (p k)) (hpb : ∀ k ω, |p k ω| ≤ 1)
    (hg : Measurable[MeasurableSpace.pi] g) (hgy : DependsOn g (Y : Set Site))
    (hF : ∀ i, Measurable[information (↑(P ∪ Z) : Set Site)] (F i))
    (hFb : ∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) :
    letI : MeasurableSpace Ω := MeasurableSpace.pi
    let μ := μspin
    |∫ ω, centered (m := MeasurableSpace.pi) μ L (F (g ω)) ω ∂μ| ≤
      d + (((∫ q, |K q - project (m := MeasurableSpace.pi) μ u K q| ∂μ.prod μ) +
      ∫ q, |H q - project (m := MeasurableSpace.pi) μ v H q| ∂μ.prod μ) +
      ∑ k, ∫ ω, |forecast (m := MeasurableSpace.pi) μ (information (↑(P ∪ Z) : Set Site))
        (fun σ => (u σ,v σ)) k ω - p k ω| ∂μ) := by
  let μ := μspin
  let D := information (↑(P ∪ Z) : Set Site)
  have hD : D ≤ MeasurableSpace.pi := Recovery.Cell.information_le _
  rw [← spin_information_union] at hJK hJH
  have hc' : cmi (White.H ν X) (truth Y) (truth Z ∪ U.read) (truth (P ∪ Z)) ≤ d^2/8 := by
    rwa [cmi_extend_base]
  obtain ⟨t,ht,hWhite⟩ := white_score hν (disjoint_union_right.mpr ⟨hYP,hYZ⟩) hYZ hd hd' hc'
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  let G (i : T) := centered (m := MeasurableSpace.pi) μ L (F i)
  have hG (i : T) : Measurable[D] (G i) := centered_measurable (m := MeasurableSpace.pi) hL (hF i)
  have hGd (i : T) : DependsOn (G i) (↑(P ∪ Z) : Set Site) := by
    apply CenterPlane.dependsOn_of_observed
    rw [← Recovery.Cell.information_eq]
    exact hG i
  let W (i : T) (q : Ω × (Ω × Ω)) := planeWeight X Y t g i (merge A B Z s q)
  have hW (i : T) : Measurable[(information A).prod ((information B).prod (information (Z : Set Site)))]
      (W i) := (planeWeight_measurable hg i).comp (measurable_merge A B Z s)
  have hWe (i : T) (ω : Ω) : W i (ω,(ω,ω)) = planeWeight X Y t g i ω := by
    apply planeWeight_local ht hgy
    intro j hj
    apply merge_diag
    rcases mem_union.mp hj with hz | hu
    · exact Or.inr hz
    · exact Or.inl (hSupport hu)
  have hp' := two_box_approximate (m := MeasurableSpace.pi) (X := D)
    (Recovery.Cell.information_le _) (Recovery.Cell.information_le _) hD le_rfl hZ hL hu hv hJK hJH hp hpb hF hFb hW
    (fun i q => planeWeight_nonneg i (merge A B Z s q)) (fun q => planeWeight_sum hg (merge A B Z s q))
  have hw := hWhite hg hgy (fun i => (hG i).mono hD le_rfl)
    (fun i ω => centered_bound (m := MeasurableSpace.pi) (μ := μ) (L := L) (hFb i) ω) hGd
  simp only [hWe] at hp'
  have abs_triangle (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact (abs_triangle _ _).trans (add_le_add hw hp')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
