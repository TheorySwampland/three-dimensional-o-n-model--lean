module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.TwoBox

/-! A white score splits into two off-plane spin arguments and one true
planar argument. Recombining the arguments on the diagonal leaves the
original score unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset MeasureTheory StatisticalMechanics Critical NonGaussian
open Scaling.Equator.Window Ramp
open Ramp.White (same Sample)
open Cell (information)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open UniqueCFT.Entropy (cmi)
local notation "Ω" => SpinConfiguration 2

private def merge (A B Z : Set Site) (s : Spin 2) (q : Ω × (Ω × Ω)) (i : Site) : Spin 2 := by
  classical
  exact if i ∈ A then q.1 i else if i ∈ B then q.2.1 i else if i ∈ Z then q.2.2 i else s

private theorem measurable_merge (A B Z : Set Site) (s : Spin 2) :
    Measurable[(information A).prod ((information B).prod (information Z))] (merge A B Z s) := by
  classical
  refine @Measurable.of_eval (Ω × (Ω × Ω)) Site (fun _ => Spin 2)
    ((information A).prod ((information B).prod (information Z))) _ _ fun i => ?_
  have coord (D : Set Site) (hi : i ∈ D) :
      Measurable[information D] (fun σ : Ω => σ i) :=
    Cell.measurable_local (measurable_pi_apply i) (fun _ _ he => he i hi)
  have ha := @measurable_fst Ω (Ω × Ω) (information A) ((information B).prod (information Z))
  have hb := @measurable_fst Ω Ω (information B) (information Z)
  have hc := @measurable_snd Ω Ω (information B) (information Z)
  have hz := @measurable_snd Ω (Ω × Ω) (information A) ((information B).prod (information Z))
  by_cases hA : i ∈ A
  · simp only [merge,ite_eq_left hA]
    exact (coord A hA).comp ha
  by_cases hB : i ∈ B
  · simp only [merge,ite_eq_right hA,ite_eq_left hB]
    exact (coord B hB).comp (hb.comp hz)
  by_cases hZ : i ∈ Z
  · simp only [merge,ite_eq_right hA,ite_eq_right hB,ite_eq_left hZ]
    exact (coord Z hZ).comp (hc.comp hz)
  simp only [merge,ite_eq_right hA,ite_eq_right hB,ite_eq_right hZ]
  exact measurable_const

private theorem merge_diag {A B Z : Set Site} {s : Spin 2} {σ : Ω} {i : Site}
    (hi : i ∈ A ∪ B ∪ Z) : merge A B Z s (σ,(σ,σ)) i = σ i := by
  unfold merge
  split_ifs with hA hB hZ
  · rfl
  · rfl
  · rfl
  · rcases hi with (hi | hi) | hi
    · exact (hA hi).elim
    · exact (hB hi).elim
    · exact (hZ hi).elim

theorem spin_information_union (A B : Set Site) :
    information A ⊔ information B = information (A ∪ B) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [Cell.information_eq,Cell.information_eq]
    exact CenterPlane.observed_mono Set.subset_union_left
  · rw [Cell.information_eq,Cell.information_eq]
    exact CenterPlane.observed_mono Set.subset_union_right
  have hm : Measurable[information A ⊔ information B] ((A ∪ B).domRestrict (π := fun _ => Spin 2)) := by
    refine @Measurable.of_eval Ω (↥(A ∪ B)) (fun _ => Spin 2)
      (information A ⊔ information B) _ _ fun x => ?_
    have coord (D : Set Site) (hx : x.val ∈ D) :
        Measurable[information D] (fun σ : Ω => σ x.val) :=
      Cell.measurable_local (measurable_pi_apply _) (fun _ _ he => he x.val hx)
    rcases x.property with hA | hB
    · exact (coord A hA).mono le_sup_left le_rfl
    · exact (coord B hB).mono le_sup_right le_rfl
  exact hm.comap_le

theorem cmi_extend_base {H : Finset Ramp.Label → ℝ} (Y Z P : Finset Site) (U : Panel) :
    cmi H (truth Y) (truth Z ∪ U.read) (truth (P ∪ Z)) =
      cmi H (truth Y) (truth Z ∪ U.read) (truth P) := by
  have hz : truth Z ∪ (truth Z ∪ U.read) = truth Z ∪ U.read := by
    rw [← union_assoc,union_self]
  simp only [cmi,truth_union]
  congr 1 <;> congr 1
  all_goals rw [← hz]; ac_rfl

variable {ν : ProbabilityMeasure Ω} {X ε d : ℝ} {P Y Z : Finset Site}
    {U : Panel} {A B : Set Site} {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {u : Ω → I} {v : Ω → J} {K H : Ω × Ω → ℝ}

theorem spin_two_box (hν : IsFreeBoundaryState betaChi ν)
    (hYP : Disjoint Y P) (hYZ : Disjoint Y Z)
    (hSupport : (U.support : Set Site) ⊆ A ∪ B)
    (hu : Measurable[information A] u) (hv : Measurable[information B] v)
    (hJK : Joint ν.toMeasure (information A) (information (B ∪ ↑(P ∪ Z))) K)
    (hJH : Joint ν.toMeasure (information B) (information (A ∪ ↑(P ∪ Z))) H)
    (hd : 0 < d) (hd' : d ≤ 1) (hε : 0 < ε)
    (hc : cmi (White.H ν X) (truth Y) (truth Z ∪ U.read) (truth P) ≤ d^2/8) :
    let μ := ν.toMeasure
    let error := (∫ q, |K q - project μ u K q| ∂μ.prod μ) +
      ∫ q, |H q - project μ v H q| ∂μ.prod μ
    ∃ n : ℕ, ∀ {L : MeasurableSpace Ω},
      letI : MeasurableSpace Ω := MeasurableSpace.pi
      information (Z : Set Site) ≤ L → L ≤ information (↑(P ∪ Z) : Set Site) →
      Measurable[L] (labels (m := MeasurableSpace.pi) μ (information (↑(P ∪ Z) : Set Site))
        (fun ω => (u ω,v ω)) n) →
      ∀ {T : Type} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
        {g : Ω → T} {F : T → Ω → ℝ},
        Measurable[MeasurableSpace.pi] g → DependsOn g (Y : Set Site) →
        (∀ i, Measurable[information (↑(P ∪ Z) : Set Site)] (F i)) →
        (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
        |∫ ω, centered (m := MeasurableSpace.pi) μ L (F (g ω)) ω ∂μ| ≤ d + (error + ε) := by
  let μ := ν.toMeasure
  let D := information (↑(P ∪ Z) : Set Site)
  have hD : D ≤ MeasurableSpace.pi := Cell.information_le _
  rw [← spin_information_union] at hJK hJH
  have hc' : cmi (White.H ν X) (truth Y) (truth Z ∪ U.read) (truth (P ∪ Z)) ≤ d^2/8 := by
    rwa [cmi_extend_base]
  obtain ⟨t,ht,hWhite⟩ := white_score hν (disjoint_union_right.mpr ⟨hYP,hYZ⟩) hYZ hd hd' hc'
  obtain ⟨n,hn⟩ := two_box (m := MeasurableSpace.pi) (Z := information (Z : Set Site)) (X := D)
    (Cell.information_le _) (Cell.information_le _) hD le_rfl hu hv hJK hJH hε
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  refine ⟨n,?_⟩
  intro L hZ hL hLab T _ _ _ g F hg hgy hF hFb
  let G (i : T) := centered (m := MeasurableSpace.pi) μ L (F i)
  have hG (i : T) : Measurable[D] (G i) := centered_measurable (m := MeasurableSpace.pi) hL (hF i)
  have hGd (i : T) : DependsOn (G i) (↑(P ∪ Z) : Set Site) := by
    apply CenterPlane.dependsOn_of_observed
    rw [← Cell.information_eq]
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
  have hp := hn hZ hL hLab hF hFb hW
    (fun i q => planeWeight_nonneg i (merge A B Z s q)) (fun q => planeWeight_sum hg (merge A B Z s q))
  have hw := hWhite hg hgy (fun i => (hG i).mono hD le_rfl)
    (fun i ω => centered_bound (m := MeasurableSpace.pi) (μ := μ) (L := L) (hFb i) ω) hGd
  simp only [hWe] at hp
  have abs_triangle (a b : ℝ) : |a| ≤ |a-b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  exact (abs_triangle _ _).trans (add_le_add hw hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
