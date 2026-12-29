module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conditional costs add when the strips are inserted first and the
crossing boxes are inserted after the strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit

open Critical Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Arm.Opening.Guard (Flat)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open scoped Topology

private theorem sum_pieces {ν : ProbabilityMeasure (SpinConfiguration 2)} {I : Type*}
    [DecidableEq I] (s : Finset I) (A : I → Finset Site) (J K : Finset Site) (δ : ℝ)
    (h : ∀ j ∈ s, ∀ t : Finset I, j ∉ t →
      Report.Layer.cmi ν (J ∪ t.biUnion A) K (A j) ≤ δ)
    (t : Finset I) (ht : Disjoint s t) :
    Report.Layer.cmi ν (J ∪ t.biUnion A) K (s.biUnion A) ≤ (s.card:ℝ)*δ := by
  induction s using Finset.induction generalizing t with
  | empty => simp [Report.Layer.cmi]
  | insert j s hj ih =>
    rw [Finset.disjoint_insert_left] at ht
    rw [Finset.biUnion_insert,Recovery.Plane.Seam.add_record,
      Finset.card_insert_of_notMem hj,Nat.cast_succ,add_mul,one_mul,add_comm ((s.card:ℝ)*δ)]
    refine add_le_add (h j (mem_insert_self j s) t ht.1) ?_
    rw [union_assoc,union_comm (t.biUnion A),← Finset.biUnion_insert]
    exact ih (fun k hk => h k (mem_insert_of_mem hk)) (insert j t)
      (Finset.disjoint_insert_right.mpr ⟨hj,ht.2⟩)

/-- Uniform cost and squared conditional-expectation error for strips
separated from the retained set and from one another, together with small
crossing boxes. All pieces remain at positive distance from the test. -/
theorem gap {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    {I H : Type*} [Fintype I] [Fintype H] {M s ε : ℝ}
    (hM : 0 ≤ M) (hs : 0 < s) (hε : 0 < ε) :
    ∃ d₀ > (0:ℝ), ∀ d ∈ Set.Ioo 0 d₀, ∃ b > (0:ℝ), ∀ᶠ i in atTop,
      ∀ (J K P : Finset Site) (A : I → Finset Site) (B : H → Finset Site),
        Flat J → Flat P → P = univ.biUnion A ∪ univ.biUnion B →
        (∀ x ∈ P, ∀ y ∈ K, s ≤ (a i).val*‖x-y‖) →
        (∀ j, ∃ (q : Fin 2) (c : ℝ), ∀ x ∈ A j,
          |(a i).val*(x q.succ:ℝ)-c| ≤ b ∧ |(a i).val*(x (1-q).succ:ℝ)| ≤ M) →
        (∀ j, ∀ x ∈ A j, ∀ y ∈ J, d ≤ (a i).val*‖x-y‖) →
        (∀ j k, j ≠ k → ∀ x ∈ A j, ∀ y ∈ A k, d ≤ (a i).val*‖x-y‖) →
        (∀ j, ∀ x ∈ B j, ∀ y ∈ B j, (a i).val*‖x-y‖ ≤ 8*d) →
        Report.Layer.cmi ν J K P ≤ ε/2 ∧
          ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
            Recovery.Plane.Seam.gap ν J (P : Set Site) F ≤ ε := by
  classical
  let C : ℝ := (Fintype.card I : ℝ) + (Fintype.card H : ℝ) + 1
  let δ := ε/(2*C)
  have hC : 0 < C := by unfold C; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hend⟩ := Recovery.Plane.Seam.endpoint_cost hν ha hs hδ
  let d₀ := min s (q/8)
  have hd₀ : 0 < d₀ := by unfold d₀; positivity
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  have hds : d ≤ s := hd.2.le.trans (min_le_left _ _)
  have hdq : 8*d ≤ q := by
    have h := hd.2.le.trans (min_le_right s (q/8))
    linarith only [h]
  obtain ⟨b,hb,haxis⟩ := axis hν ha hM hd.1 hδ
  refine ⟨b,hb,?_⟩
  filter_upwards [haxis,hend] with i hi he J K P A B hJ hP hp hsep hA hnear hpair hB
  let S : Finset Site := univ.biUnion A
  let T : Finset Site := univ.biUnion B
  have hSA (j : I) : A j ⊆ S := fun x hx => mem_biUnion.mpr ⟨j,mem_univ j,hx⟩
  have hTB (j : H) : B j ⊆ T := fun x hx => mem_biUnion.mpr ⟨j,mem_univ j,hx⟩
  have hSP : S ⊆ P := hp.symm ▸ subset_union_left
  have hTP : T ⊆ P := hp.symm ▸ subset_union_right
  have hSA' (j : I) : A j ⊆ P := (hSA j).trans hSP
  have hTB' (j : H) : B j ⊆ P := (hTB j).trans hTP
  have hS : Report.Layer.cmi ν J K S ≤ (Fintype.card I : ℝ)*δ := by
    simpa only [Finset.biUnion_empty,Finset.union_empty,Finset.card_univ] using
      (sum_pieces (ν := ν) univ A J K δ (by
        intro j _ t hj
        obtain ⟨k,c,hbox⟩ := hA j
        refine hi k (J ∪ t.biUnion A) K (A j) c (fun x hx => hP x (hSA' j hx)) hbox ?_
        intro x hx y hy
        rcases mem_union.mp hy with hy | hy
        · rcases mem_union.mp hy with hy | hy
          · exact hnear j x hx y hy
          · obtain ⟨k,hk,hy⟩ := mem_biUnion.mp hy
            exact hpair j k (fun h => hj (h ▸ hk)) x hx y hy
        · exact hds.trans (hsep x (hSA' j hx) y hy)) ∅ (by simp))
  have hT : Report.Layer.cmi ν (J ∪ S) K T ≤ (Fintype.card H : ℝ)*δ := by
    simpa only [Finset.biUnion_empty,Finset.union_empty,Finset.card_univ] using
      (sum_pieces (ν := ν) univ B (J ∪ S) K δ (by
        intro j _ t _
        have hR : Flat ((J ∪ S) ∪ t.biUnion B) := by
          intro x hx
          rcases mem_union.mp hx with hx | hx
          · exact (mem_union.mp hx).elim (hJ x) (fun hx => hP x (hSP hx))
          · obtain ⟨k,_,hx⟩ := mem_biUnion.mp hx
            exact hP x (hTB' k hx)
        rcases (B j).eq_empty_or_nonempty with hb' | ⟨o,ho⟩
        · rw [hb']
          simpa [Report.Layer.cmi] using hδ.le
        exact he _ K (B j) o hR (fun x hx => (hB j x hx o ho).trans hdq)
          (fun y hy => by rw [norm_sub_rev y o]; exact hsep o (hTB' j ho) y hy))
        ∅ (by simp))
  have hcost : Report.Layer.cmi ν J K P ≤ ε/2 := by
    rw [hp,Recovery.Plane.Seam.add_record]
    have hsum : 2*C*δ = ε := by unfold δ; field_simp
    dsimp only [C] at hsum
    nlinarith only [hS,hT,hsum,hδ]
  refine ⟨hcost,fun F hF hdep => Recovery.Plane.Seam.gap_of_cost hν ?_ hF hdep hcost⟩
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := hsep x hy x hx
  rw [sub_self,norm_zero,mul_zero] at h
  exact hs.not_ge h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit
end
