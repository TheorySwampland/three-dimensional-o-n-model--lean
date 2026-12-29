module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Slit.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conditional costs of finitely many axial slits and crossing boxes
add along the record. Earlier readings only enlarge the retained near
record, so the slit hypothesis continues to hold at each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Slit

open Critical Scaling Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Arm.Opening.Guard (Flat)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open scoped Topology

private theorem sum_pieces {ν : ProbabilityMeasure (SpinConfiguration 2)} {I : Type*} [DecidableEq I]
    (s : Finset I) (A : I → Finset Site) (J K : Finset Site) (δ : ℝ)
    (hA : ∀ j ∈ s, Flat (A j))
    (h : ∀ j ∈ s, ∀ R : Finset Site, J ⊆ R → Flat R → Report.Layer.cmi ν R K (A j) ≤ δ)
    (R : Finset Site) (hJR : J ⊆ R) (hR : Flat R) :
    Report.Layer.cmi ν R K (s.biUnion A) ≤ (s.card:ℝ)*δ := by
  induction s using Finset.induction generalizing R with
  | empty => simp [Report.Layer.cmi]
  | insert j s hj ih =>
    rw [Finset.biUnion_insert,Seam.add_record,Finset.card_insert_of_notMem hj,Nat.cast_succ,
      add_mul,one_mul,add_comm ((s.card:ℝ)*δ)]
    have hj' := Finset.mem_insert_self j s
    exact add_le_add (h j hj' R hJR hR)
      (ih (fun k hk => hA k (Finset.mem_insert_of_mem hk))
        (fun k hk => h k (Finset.mem_insert_of_mem hk)) (R ∪ A j) (hJR.trans subset_union_left)
        (fun x hx => (Finset.mem_union.mp hx).elim (hR x) (hA j hj' x)))

theorem gap {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    {I H : Type*} [Fintype I] [Fintype H] {M s ε : ℝ}
    (hM : 0 ≤ M) (hs : 0 < s) (hε : 0 < ε) :
    ∃ d₀ > (0:ℝ), ∀ d ∈ Set.Ioo 0 d₀, ∃ b > (0:ℝ), ∀ᶠ i in atTop,
      ∀ (J K P : Finset Site) (A : I → Finset Site) (B : H → Finset Site),
        Flat J → Flat P → P = univ.biUnion A ∪ univ.biUnion B →
        (∀ x ∈ P, ∀ y ∈ K, s ≤ (a i).val*‖x-y‖) →
        (∀ j, ∃ (q : Fin 2) (c : ℝ),
          (∀ x ∈ A j, |location (a i) x q.succ-c| ≤ b ∧ ∀ k : Fin 2, |location (a i) x k.succ| ≤ M) ∧
          (∀ x : Site, x 0 = 0 → ∀ y ∈ A j, (a i).val*‖x-y‖ ≤ d →
            x ∈ J ∨ |location (a i) x q.succ-c| ≤ b)) →
        (∀ j, ∀ x ∈ B j, ∀ y ∈ B j, (a i).val*‖x-y‖ ≤ 8*d) →
        ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
          Seam.gap ν J (P : Set Site) F ≤ ε := by
  classical
  let C : ℝ := (Fintype.card I : ℝ) + (Fintype.card H : ℝ) + 1
  let δ := ε/(2*C)
  have hC : 0 < C := by unfold C; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hend⟩ := Seam.endpoint_cost hν ha hs hδ
  let d₀ := min s (q/8)
  have hd₀ : 0 < d₀ := by unfold d₀; positivity
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  have hds : d ≤ s := hd.2.le.trans (min_le_left _ _)
  have hdq : 8*d ≤ q := by
    have h := hd.2.le.trans (min_le_right s (q/8))
    linarith only [h]
  obtain ⟨b,hb,haxis⟩ := axis hν ha hM hd.1 hδ
  refine ⟨b,hb,?_⟩
  filter_upwards [haxis,hend] with i hi he J K P A B hJ hP hp hsep hA hB F hF hdep
  let S : Finset Site := univ.biUnion A
  let T : Finset Site := univ.biUnion B
  have hSA (j : I) : A j ⊆ S := fun x hx => mem_biUnion.mpr ⟨j,mem_univ j,hx⟩
  have hTB (j : H) : B j ⊆ T := fun x hx => mem_biUnion.mpr ⟨j,mem_univ j,hx⟩
  have hSP : S ⊆ P := hp.symm ▸ subset_union_left
  have hTP : T ⊆ P := hp.symm ▸ subset_union_right
  have hSA' (j : I) : A j ⊆ P := (hSA j).trans hSP
  have hTB' (j : H) : B j ⊆ P := (hTB j).trans hTP
  have hS : Report.Layer.cmi ν J K S ≤ (Fintype.card I : ℝ)*δ := by
    refine sum_pieces univ A J K δ (fun j _ x hx => hP x (hSA' j hx)) ?_ J le_rfl hJ
    intro j _ R hJR hR
    obtain ⟨k,c,hbox,hnear⟩ := hA j
    exact hi k R K (A j) c hR (fun x hx => hP x (hSA' j hx))
      (fun x hx => ⟨(hbox x hx).1,(hbox x hx).2 (1-k)⟩)
      (fun x hzero y hy hxy => (hnear x hzero y hy hxy).imp (fun hx => hJR hx) id)
      (fun x hx y hy => hds.trans (hsep x (hSA' j hx) y hy))
  have hT : Report.Layer.cmi ν (J ∪ S) K T ≤ (Fintype.card H : ℝ)*δ := by
    refine sum_pieces univ B J K δ (fun j _ x hx => hP x (hTB' j hx)) ?_ (J ∪ S) subset_union_left ?_
    · intro j _ R _ hR
      rcases (B j).eq_empty_or_nonempty with hb'|⟨o,ho⟩
      · rw [hb']
        have hzero : Report.Layer.cmi ν R K ∅ = 0 := by simp [Report.Layer.cmi]
        rw [hzero]
        exact hδ.le
      exact he R K (B j) o hR (fun x hx => (hB j x hx o ho).trans hdq)
        (fun y hy => by rw [norm_sub_rev y o]; exact hsep o (hTB' j ho) y hy)
    · exact fun x hx => (mem_union.mp hx).elim (hJ x) (fun hx => hP x (hSP hx))
  have hcost : Report.Layer.cmi ν J K P ≤ ε/2 := by
    rw [hp,Seam.add_record]
    have hsum : 2*C*δ = ε := by unfold δ; field_simp
    dsimp only [C] at hsum
    nlinarith only [hS,hT,hsum,hδ]
  refine Seam.gap_of_cost hν ?_ hF hdep hcost
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := hsep x hy x hx
  rw [sub_self,norm_zero,mul_zero] at h
  exact hs.not_ge h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Slit
end
