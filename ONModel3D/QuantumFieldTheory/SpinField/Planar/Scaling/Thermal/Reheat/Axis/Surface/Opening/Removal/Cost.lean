module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Pieces
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Seam.Thin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Estimate the two long parts of a slit at a fixed physical
scale with the thin-column bound. The endpoint cost is controlled
separately for each of the eight possible pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Finset StatisticalMechanics
open Equator.Arm.Opening.Guard (Flat Column spot)
open Recovery.Plane.Seam (quarter quarter_cell quarter_coordinate inverse_mesh gap)
open Recovery.Plane.Hole.Seam.Geometry
open Opening.Exterior.Seam (gap_of_cost add_record)
open Planar.Stress.Fixed.Gap.Report (Test)
open scoped Topology

private theorem conditional_le_joint (β : Band) {J K Q : Finset Site}
    (h : Disjoint Q (J ∪ K)) : Guard.information β J K Q ≤ Guard.information β ∅ Q (J ∪ K) := by
  rw [Guard.swap β J K Q]
  have he := Guard.release (A := ∅) β (show K ⊆ J ∪ K from subset_union_right)
    (show J \ ∅ ⊆ J ∪ K by simpa only [sdiff_empty] using (subset_union_left : J ⊆ J ∪ K)) h
  simpa only [inter_empty] using he

theorem thin_cost {a : ℕ → Spacing} {B : ℕ → Band} {l : Filter ℕ} (hs : Guard.Thin)
    (ha : Tendsto (fun i => (a i).val) l (𝓝 0))
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (B i)) l (𝓝 0))
    {M d ε : ℝ} (hM : 0 ≤ M) (hd : 0 < d) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∀ᶠ i in l, ∀ (J K P : Finset Site) (c : ℝ),
      Flat P →
      (∀ x ∈ P, |(a i).val*(x 2:ℝ)-c| ≤ b ∧ |(a i).val*(x 1:ℝ)| ≤ M) →
      (∀ x ∈ P, ∀ y ∈ J ∪ K, d ≤ (a i).val*‖x-y‖) →
      Guard.information (B i) J K P ≤ ε := by
  let R := M+1
  have hR : 0 < R := by dsimp only [R]; linarith only [hM]
  obtain ⟨width,hwidth,hcol⟩ := hs (d/R) ε (div_pos hd hR) hε
  let b := width*R/2
  have hb : 0 < b := by dsimp only [b]; positivity
  have ht := (inverse_mesh ha).const_mul_atTop hR
  refine ⟨b,hb,?_⟩
  have hmr : Tendsto (fun i => R*(a i).val⁻¹ * Thermal.m (B i)) l (𝓝 0) := by
    simpa only [mul_assoc,mul_zero] using hmass.const_mul R
  filter_upwards [hcol.along ht hmr,ha.eventually_le_const hb] with i hi hb'
    J K P c hP hbox hgap
  let A := (a i).val
  have hA : 0 < A := (a i).property
  have hdis : Disjoint P (J ∪ K) := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hgap x hx x hy
    rw [sub_self,norm_zero,mul_zero] at h
    exact hd.not_ge h
  refine (conditional_le_joint (B i) hdis).trans ?_
  let z : Site := Pi.single 2 (-round (c/A))
  have hlat (x : Site) : (z+x) 2 = -(round (c/A)) + x 2 ∧ (z+x) 1 = x 1 := by
    simp [z]
  have hz : Flat (move z P) := by
    intro x hx
    obtain ⟨y,rfl⟩ := (Equiv.addLeft z).surjective x
    have hy : y ∈ P := (mem_move z y).mp hx
    simpa [z] using hP y hy
  have hfit : ∀ x ∈ move z P, spot quarter x ∈ Column width (R*A⁻¹) := by
    intro x hx
    obtain ⟨y,rfl⟩ := (Equiv.addLeft z).surjective x
    have hy : y ∈ P := (mem_move z y).mp hx
    obtain ⟨h₁,h₂⟩ := hbox y hy
    obtain ⟨hr,hm⟩ := quarter_coordinate (z+y)
    obtain ⟨hl₁,hl₂⟩ := hlat y
    change |(spot quarter (z+y)).re| ≤ width*(R*A⁻¹) ∧
      |(spot quarter (z+y)).im| ≤ 2*(R*A⁻¹)
    rw [hr,hm,hl₁,hl₂,abs_neg,Int.cast_add,Int.cast_neg]
    have hc := abs_sub_round (c/A)
    have hp : |(y 2:ℝ) - c/A| ≤ b/A := by
      apply (le_div_iff₀' hA).mpr
      calc
        _ = |A*((y 2:ℝ)-c/A)| := by rw [abs_mul,abs_of_pos hA]
        _ = |A*(y 2:ℝ)-c| := by congr 1; field_simp
        _ ≤ b := h₁
    constructor
    · rw [add_comm,← sub_eq_add_neg]
      refine (abs_sub_le _ (c/A) _).trans ((add_le_add hp hc).trans ?_)
      rw [← div_eq_mul_inv,← mul_div_assoc]
      apply (le_div_iff₀ hA).mpr
      rw [add_mul,div_mul_cancel₀ _ hA.ne']
      have hh : A ≤ b := hb'
      dsimp only [b] at hh ⊢
      nlinarith only [hh,mul_pos hwidth hR]
    · rw [← div_eq_mul_inv,← mul_div_assoc]
      apply (le_div_iff₀' hA).mpr
      calc
        _ = |A*(y 1:ℝ)| := by rw [abs_mul,abs_of_pos hA]
        _ ≤ M := h₂
        _ ≤ _ := by dsimp only [R]; linarith only [hM]
  have he := hi quarter quarter_cell (move z P) (move z (J ∪ K)) hz hfit ?_
  · rw [← Guard.translated_cmi (B i) z ∅ P (J ∪ K)]
    simpa only [show move z (∅ : Finset Site) = ∅ by simp [move]] using he
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := (Equiv.addLeft z).surjective x
    obtain ⟨v,rfl⟩ := (Equiv.addLeft z).surjective y
    have hu : u ∈ P := (mem_move z u).mp hx
    have hv : v ∈ J ∪ K := (mem_move z v).mp hy
    change d/R*(R*A⁻¹) ≤ ‖z+u-(z+v)‖
    rw [add_sub_add_left_eq_sub,show d/R*(R*A⁻¹) = d/A by field_simp]
    exact (div_le_iff₀' hA).mpr (hgap u hu v hv)

private theorem flat_union {J P : Finset Site} (hJ : Flat J) (hP : Flat P) : Flat (J ∪ P) :=
  fun _ h => (Finset.mem_union.mp h).elim (hJ _) (hP _)

private theorem pieces_cost (β : Band) {I : Type*} [DecidableEq I] (s : Finset I) (P : I → Finset Site)
    (K : Finset Site) (ε : ℝ) (hP : ∀ i ∈ s, Flat (P i))
    (h : ∀ i ∈ s, ∀ J : Finset Site, Flat J → Guard.information β J K (P i) ≤ ε)
    (J : Finset Site) (hJ : Flat J) :
    Guard.information β J K (s.biUnion P) ≤ (s.card:ℝ)*ε := by
  induction s using Finset.induction generalizing J with
  | empty => simp [Guard.information,Detect.Displacement.Report.Layer.cmi]
  | insert i s his ih =>
    rw [Finset.biUnion_insert,add_record,Finset.card_insert_of_notMem his,Nat.cast_succ,add_mul,one_mul,
      add_comm ((s.card:ℝ)*ε)]
    exact add_le_add (h i (Finset.mem_insert_self ..) J hJ)
      (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))
        (fun j hj => h j (Finset.mem_insert_of_mem hj)) _
        (flat_union hJ (hP i (Finset.mem_insert_self ..))))

theorem finite_cover (β : Band)
    {a : Spacing} {u v : ℂ} {δ M w d b₁ b₂ ε : ℝ}
    (huv : u.im ≤ v.im) (hd : 0 < d) (hdδ : d < δ/4) (hw : w ≤ d/4)
    (hbot : -(M-1)+2*d ≤ u.im-δ) (htop : v.im+δ ≤ M-1-2*d)
    (hb₁ : 2*w ≤ b₁) (hb₂ : 2*d ≤ b₂) (hε : 0 < ε)
    (hthin : ∀ (J K P : Finset Site) (c : ℝ), Flat P →
      (∀ x ∈ P, |a.val*(x 2:ℝ)-c| ≤ b₁ ∧ |a.val*(x 1:ℝ)| ≤ M) →
      (∀ x ∈ P, ∀ y ∈ J ∪ K, d ≤ a.val*‖x-y‖) →
      Guard.information β J K P ≤ ε/20)
    (hend : ∀ (J K P : Finset Site) (o : Site),
      Flat J → (∀ x ∈ P, a.val*‖x-o‖ ≤ b₂) → (∀ y ∈ K, δ/4 ≤ a.val*‖y-o‖) →
      Guard.information β J K P ≤ ε/20)
    {J K Q : Finset Site} (hJ : (J : Set Site) ⊆ base a u v δ M)
    (hQ : (Q : Set Site) ⊆ (⋃ b : Fin 2, subject a u v δ M w d b) ∪
      (⋃ b : Fin 2, ⋃ e : Fin 4, endpoint a u v δ M w d b e))
    (hK : ∀ y ∈ K, u.im-δ/2 ≤ a.val*(y 2:ℝ) ∧ a.val*(y 2:ℝ) ≤ v.im+δ/2)
    {F : SpinConfiguration 2 → ℝ} (hF : Test F 1) (hdep : DependsOn F (K : Set Site)) :
    gap (XY.freeState β) J (Q : Set Site) F ≤ ε := by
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
      Guard.information β B K (E p) ≤ ε/20 := by
    rcases (E p).eq_empty_or_nonempty with hz|⟨o,ho⟩
    · rw [hz]
      have hzero : Guard.information β B K ∅ = 0 := by simp [Guard.information,Detect.Displacement.Report.Layer.cmi]
      rw [hzero]
      positivity
    have ho' := (Finset.mem_filter.mp ho).2
    exact hend B K (E p) o hB (fun x hx =>
      (endpoint_diameter hd.le (by linarith only [hd,hw]) (Finset.mem_filter.mp hx).2 ho').trans hb₂)
      (fun y hy => by rw [norm_sub_rev y o]; exact endpoint_test hsep ho' (hK y hy).1 (hK y hy).2)
  have hs₂ := pieces_cost β univ E K (ε/20) (fun p _ => hE p)
    (fun p _ => he p) (J ∪ L) (flat_union hJK (flat_union (hS 0) (hS 1)))
  have hcost : Guard.information β J K Q ≤ ε/2 := by
    rw [hU,add_record,show L = S 0 ∪ S 1 from rfl,add_record]
    change Guard.information β (J ∪ L) K R ≤ ((univ : Finset (Fin 2 × Fin 4)).card:ℝ)*(ε/20) at hs₂
    have hc : ((univ : Finset (Fin 2 × Fin 4)).card:ℝ) = 8 := by simp
    rw [hc] at hs₂
    linarith only [hs₀,hs₁,hs₂]
  refine gap_of_cost β ?_ hF hdep hcost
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Removal
end
