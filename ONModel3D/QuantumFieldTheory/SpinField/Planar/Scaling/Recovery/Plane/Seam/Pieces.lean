module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Exhaust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam.Geometry

/-! Observe the two strip interiors before the endpoint boxes. An
endpoint may meet the retained record or any earlier piece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam

open Critical Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Arm.Opening.Guard (Flat)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open Hole.Seam.Geometry
open Cell (information)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem flat_union {J P : Finset Site} (hJ : Flat J) (hP : Flat P) : Flat (J ∪ P) :=
  fun _ h => (Finset.mem_union.mp h).elim (hJ _) (hP _)

private theorem pieces_cost {I : Type*} [DecidableEq I] (s : Finset I) (P : I → Finset Site)
    (K : Finset Site) (ε : ℝ) (hP : ∀ i ∈ s, Flat (P i))
    (h : ∀ i ∈ s, ∀ J : Finset Site, Flat J → Report.Layer.cmi ν J K (P i) ≤ ε)
    (J : Finset Site) (hJ : Flat J) :
    Report.Layer.cmi ν J K (s.biUnion P) ≤ (s.card:ℝ)*ε := by
  induction s using Finset.induction generalizing J with
  | empty => simp [Report.Layer.cmi]
  | insert i s his ih =>
    rw [Finset.biUnion_insert,add_record,Finset.card_insert_of_notMem his,Nat.cast_succ,add_mul,one_mul,
      add_comm ((s.card:ℝ)*ε)]
    exact add_le_add (h i (Finset.mem_insert_self ..) J hJ)
      (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))
        (fun j hj => h j (Finset.mem_insert_of_mem hj)) _
        (flat_union hJ (hP i (Finset.mem_insert_self ..))))

theorem finite_cover (hν : IsFreeBoundaryState betaChi ν)
    {a : Spacing} {u v : ℂ} {δ M w d b₁ b₂ ε : ℝ}
    (huv : u.im ≤ v.im) (hd : 0 < d) (hdδ : d < δ/4) (hw : w ≤ d/4)
    (hbot : -(M-1)+2*d ≤ u.im-δ) (htop : v.im+δ ≤ M-1-2*d)
    (hb₁ : 2*w ≤ b₁) (hb₂ : 2*d ≤ b₂) (hε : 0 < ε)
    (hthin : ∀ (J K P : Finset Site) (c : ℝ), Flat P →
      (∀ x ∈ P, |a.val*(x 2:ℝ)-c| ≤ b₁ ∧ |a.val*(x 1:ℝ)| ≤ M) →
      (∀ x ∈ P, ∀ y ∈ J ∪ K, d ≤ a.val*‖x-y‖) →
      Report.Layer.cmi ν J K P ≤ ε/20)
    (hend : ∀ (J K P : Finset Site) (o : Site),
      Flat J → (∀ x ∈ P, a.val*‖x-o‖ ≤ b₂) → (∀ y ∈ K, δ/4 ≤ a.val*‖y-o‖) →
      Report.Layer.cmi ν J K P ≤ ε/20)
    {J K Q : Finset Site} (hJ : (J : Set Site) ⊆ base a u v δ M)
    (hQ : (Q : Set Site) ⊆ (⋃ b : Fin 2, subject a u v δ M w d b) ∪
      (⋃ b : Fin 2, ⋃ e : Fin 4, endpoint a u v δ M w d b e))
    (hK : ∀ y ∈ K, u.im-δ/2 ≤ a.val*(y 2:ℝ) ∧ a.val*(y 2:ℝ) ≤ v.im+δ/2)
    {F : SpinConfiguration 2 → ℝ} (hF : Test F 1) (hdep : DependsOn F (K : Set Site)) :
    gap ν J (Q : Set Site) F ≤ ε := by
  classical
  let S (b : Fin 2) := Q.filter fun x => x ∈ subject a u v δ M w d b
  let E (p : Fin 2 × Fin 4) := Q.filter fun x => x ∈ endpoint a u v δ M w d p.1 p.2
  let L := S 0 ∪ S 1
  let R := (univ : Finset (Fin 2 × Fin 4)).biUnion E
  have hU : Q = L ∪ R := by
    ext x
    constructor
    · intro hx
      rcases hQ hx with h | h
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        refine Finset.mem_union_left _ ?_
        fin_cases j
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hj⟩)
      · obtain ⟨b,h⟩ := Set.mem_iUnion.mp h
        obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(b,e),Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,he⟩⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (Finset.mem_union.mp hx).elim (fun h => (Finset.mem_filter.mp h).1)
          (fun h => (Finset.mem_filter.mp h).1)
      · obtain ⟨_,_,hi⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hi).1
  have hsep : 2*w ≤ δ/4 := by linarith only [hdδ,hw,hd]
  have hS (b : Fin 2) : Flat (S b) := fun _ hx => (subject_geometry (Finset.mem_filter.mp hx).2).1
  have hE (p : Fin 2 × Fin 4) : Flat (E p) := fun _ hx => endpoint_flat (Finset.mem_filter.mp hx).2
  have hJK : Flat J := fun _ hx => (mem_base_iff.mp (hJ hx)).1
  have hspan (b : Fin 2) : ∀ x ∈ S b,
      |a.val*(x 2:ℝ)-height u v δ b| ≤ b₁ ∧ |a.val*(x 1:ℝ)| ≤ M :=
    fun _ hx => let h := subject_geometry (Finset.mem_filter.mp hx).2
      ⟨h.2.1.trans hb₁,h.2.2⟩
  have hfar (b : Fin 2) : ∀ x ∈ S b, ∀ y ∈ J ∪ K, d ≤ a.val*‖x-y‖ := by
    intro x hx y hy
    have hx' := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_union.mp hy with hy|hy
    · exact subject_base huv hd hdδ hw hbot htop hx' (hJ hy)
    · exact subject_test hdδ.le hsep hx' (hK y hy).1 (hK y hy).2
  have hfar' : ∀ x ∈ S 1, ∀ y ∈ (J ∪ S 0) ∪ K, d ≤ a.val*‖x-y‖ := by
    intro x hx y hy
    rw [Finset.union_right_comm] at hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact hfar 1 x hx y hy
    · exact subject_subject huv (by linarith only [hdδ,hw,hd]) (by decide : (1:Fin 2) ≠ 0)
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hs₀ := hthin J K (S 0) _ (hS 0) (hspan 0) (hfar 0)
  have hs₁ := hthin (J ∪ S 0) K (S 1) _ (hS 1) (hspan 1) hfar'
  have he (p : Fin 2 × Fin 4) (B : Finset Site) (hB : Flat B) :
      Report.Layer.cmi ν B K (E p) ≤ ε/20 := by
    rcases (E p).eq_empty_or_nonempty with hz|⟨o,ho⟩
    · rw [hz]
      have hzero : Report.Layer.cmi ν B K ∅ = 0 := by simp [Report.Layer.cmi]
      rw [hzero]
      positivity
    have ho' := (Finset.mem_filter.mp ho).2
    exact hend B K (E p) o hB (fun x hx =>
      (endpoint_diameter hd.le (by linarith only [hd,hw]) (Finset.mem_filter.mp hx).2 ho').trans hb₂)
      (fun y hy => by rw [norm_sub_rev y o]; exact endpoint_test hsep ho' (hK y hy).1 (hK y hy).2)
  have hs₂ := pieces_cost (ν := ν) univ E K (ε/20) (fun p _ => hE p)
    (fun p _ => he p) (J ∪ L) (flat_union hJK (flat_union (hS 0) (hS 1)))
  have hcost : Report.Layer.cmi ν J K Q ≤ ε/2 := by
    rw [hU,add_record,show L = S 0 ∪ S 1 from rfl,add_record]
    change Report.Layer.cmi ν (J ∪ L) K R ≤ ((univ : Finset (Fin 2 × Fin 4)).card:ℝ)*(ε/20) at hs₂
    have hc : ((univ : Finset (Fin 2 × Fin 4)).card:ℝ) = 8 := by simp
    rw [hc] at hs₂
    linarith only [hs₀,hs₁,hs₂]
  refine gap_of_cost hν ?_ hF hdep hcost
  refine Finset.disjoint_left.mpr fun y hy hq => ?_
  rcases hQ hq with h|h
  · obtain ⟨b,h⟩ := Set.mem_iUnion.mp h
    have hh := subject_test hdδ.le hsep h (hK y hy).1 (hK y hy).2
    rw [sub_self,norm_zero,mul_zero] at hh
    exact hd.not_ge hh
  · obtain ⟨b,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨e,h⟩ := Set.mem_iUnion.mp h
    have hh := endpoint_test hsep h (hK y hy).1 (hK y hy).2
    rw [sub_self,norm_zero,mul_zero] at hh
    linarith only [hh,hd,hdδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam
end
