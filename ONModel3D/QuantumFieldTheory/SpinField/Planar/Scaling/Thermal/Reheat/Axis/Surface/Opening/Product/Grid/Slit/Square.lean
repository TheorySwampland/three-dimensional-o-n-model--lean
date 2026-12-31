module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Square

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bound the information of separated strips before adding their crossing boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open Equator.Contact.Outer.Multiply.Grid.Slit
open Equator.Arm.Opening.Guard (Flat Column spot)
open Planar.Stress.Fixed.Gap.Report (Test)
open scoped Topology

open Finset
open Opening.Exterior.Seam (add_record endpoint_cost gap_of_cost)
open Guard (information)

private theorem sum_pieces {β : Band} {I : Type*}
    [DecidableEq I] (s : Finset I) (A : I → Finset Site) (J K : Finset Site) (δ : ℝ)
    (h : ∀ j ∈ s, ∀ t : Finset I, j ∉ t →
      information β (J ∪ t.biUnion A) K (A j) ≤ δ)
    (t : Finset I) (ht : Disjoint s t) :
    information β (J ∪ t.biUnion A) K (s.biUnion A) ≤ (s.card:ℝ)*δ := by
  induction s using Finset.induction generalizing t with
  | empty => simp [information, Detect.Displacement.Report.Layer.cmi]
  | insert j s hj ih =>
    rw [Finset.disjoint_insert_left] at ht
    rw [Finset.biUnion_insert,add_record,
      Finset.card_insert_of_notMem hj,Nat.cast_succ,add_mul,one_mul,add_comm ((s.card:ℝ)*δ)]
    refine add_le_add (h j (mem_insert_self j s) t ht.1) ?_
    rw [union_assoc,union_comm (t.biUnion A),← Finset.biUnion_insert]
    exact ih (fun k hk => h k (mem_insert_of_mem hk)) (insert j t)
      (Finset.disjoint_insert_right.mpr ⟨hj,ht.2⟩)

/-- Uniform cost and squared conditional-expectation error for strips
separated from the retained set and from one another, together with small
crossing boxes. All pieces remain at positive distance from the test. -/
theorem gap {β : ℕ → Band} {a : ℕ → Spacing}
    (hc : Guard.Corner) (ht : Guard.Thin) (ha : Vanishing a)
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (β i)) atTop (𝓝 0))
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
        information (β i) J K P ≤ ε/2 ∧
          ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
            Recovery.Plane.Seam.gap (XY.freeState (β i)) J (P : Set Site) F ≤ ε := by
  classical
  let C : ℝ := (Fintype.card I : ℝ) + (Fintype.card H : ℝ) + 1
  let δ := ε/(2*C)
  have hC : 0 < C := by unfold C; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hend⟩ := endpoint_cost hc ha hmass hs hδ
  let d₀ := min s (q/8)
  have hd₀ : 0 < d₀ := by unfold d₀; positivity
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  have hds : d ≤ s := hd.2.le.trans (min_le_left _ _)
  have hdq : 8*d ≤ q := by
    have h := hd.2.le.trans (min_le_right s (q/8))
    linarith only [h]
  obtain ⟨b,hb,haxis⟩ := axis ht ha hmass hM hd.1 hδ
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
  have hS : information (β i) J K S ≤ (Fintype.card I : ℝ)*δ := by
    simpa only [Finset.biUnion_empty,Finset.union_empty,Finset.card_univ] using
      (sum_pieces (β := β i) univ A J K δ (by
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
  have hT : information (β i) (J ∪ S) K T ≤ (Fintype.card H : ℝ)*δ := by
    simpa only [Finset.biUnion_empty,Finset.union_empty,Finset.card_univ] using
      (sum_pieces (β := β i) univ B (J ∪ S) K δ (by
        intro j _ t _
        have hR : Flat ((J ∪ S) ∪ t.biUnion B) := by
          intro x hx
          rcases mem_union.mp hx with hx | hx
          · exact (mem_union.mp hx).elim (hJ x) (fun hx => hP x (hSP hx))
          · obtain ⟨k,_,hx⟩ := mem_biUnion.mp hx
            exact hP x (hTB' k hx)
        rcases (B j).eq_empty_or_nonempty with hb' | ⟨o,ho⟩
        · rw [hb']
          simpa [information, Detect.Displacement.Report.Layer.cmi] using hδ.le
        exact he _ K (B j) o hR (fun x hx => (hB j x hx o ho).trans hdq)
          (fun y hy => by rw [norm_sub_rev y o]; exact hsep o (hTB' j ho) y hy))
        ∅ (by simp))
  have hcost : information (β i) J K P ≤ ε/2 := by
    rw [hp,add_record]
    have hsum : 2*C*δ = ε := by unfold δ; field_simp
    dsimp only [C] at hsum
    nlinarith only [hS,hT,hsum,hδ]
  refine ⟨hcost,fun F hF hdep => gap_of_cost (β i) ?_ hF hdep hcost⟩
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := hsep x hy x hx
  rw [sub_self,norm_zero,mul_zero] at h
  exact hs.not_ge h

open Equator.Loop.Time.Lower.Contact (squareUnion squareUnion_window)
open Recovery (location)
open Recovery.Plane.Footprint.Exterior.Grid (sites position mem_sites coord_position)
open Recovery.Plane.Hole.Rectangle (coord)

theorem square_gap {β : ℕ → Band} {a : ℕ → Spacing}
    (hc : Guard.Corner) (hthin : Guard.Thin) (ha : Vanishing a)
    (hmass : Tendsto (fun i => (a i).val⁻¹ * Thermal.m (β i)) atTop (𝓝 0))
    {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r s ε : ℝ}
    (hface : AvoidsFaces C S r) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      ∀ J K P : Finset Site,
        (↑J : Set Site) ⊆ sites (a i) (closure (squareUnion S r))ᶜ →
        (↑P : Set Site) ⊆ sites (a i) (closure (squareUnion S r) ∩ band C w) →
        (∀ y ∈ K, s ≤ (a i).val*(y 0:ℝ)) →
        information (β i) J K P ≤ ε/2 ∧
          ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (K : Set Site) →
            Recovery.Plane.Seam.gap (XY.freeState (β i)) J (P : Set Site) F ≤ ε := by
  classical
  let U := closure (squareUnion S r)
  obtain ⟨M₀,hM₀⟩ := (squareUnion_window S r).bounded.closure.exists_norm_le
  let M := max 0 M₀
  have hM {z : ℂ} (hz : z ∈ U) : ‖z‖ ≤ M := (hM₀ z hz).trans (le_max_right _ _)
  obtain ⟨d₀,hd₀,hgap⟩ :=
    gap hc hthin ha hmass (I := Line C) (H := Crossing C S r) (le_max_left 0 M₀) hs hε
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd',hcenter,hface'⟩ :=
    (hpos.and ((ht.eventually_lt_const hd₀).and ((line_margin (C := C)).and (face_margin hface)))).exists
  obtain ⟨b,hb,hW⟩ := hgap d ⟨hd,hd'⟩
  filter_upwards [ht.eventually_le_const hd,ht.eventually_le_const hb] with w hwd hwb
  filter_upwards [hW] with i hi
  intro J K P hJ hP hK
  let A (j : Line C) := P.filter fun x => position (a i) x ∈ strip S r w d j
  let B (j : Crossing C S r) := P.filter fun x => position (a i) x ∈ crossing w d j
  have hA {j : Line C} {x : Site} :
      x ∈ A j ↔ x ∈ P ∧ position (a i) x ∈ strip S r w d j := Finset.mem_filter
  have hB {j : Crossing C S r} {x : Site} :
      x ∈ B j ↔ x ∈ P ∧ position (a i) x ∈ crossing w d j := Finset.mem_filter
  have hsplit : P = univ.biUnion A ∪ univ.biUnion B := by
    ext x
    simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,hA,hB]
    constructor
    · intro hx
      rcases band_cover (S := S) (r := r) (d := d) (mem_sites.mp (hP hx)).2.2 with
        ⟨j,hj⟩ | ⟨j,hj⟩
      · exact Or.inl ⟨j,hx,hj⟩
      · exact Or.inr ⟨j,hx,hj⟩
    · rintro (⟨_,hx,_⟩ | ⟨_,hx,_⟩) <;> exact hx
  have hJ₀ : Flat J := fun _ hx => (mem_sites.mp (hJ hx)).1
  have hP₀ : Flat P := fun _ hx => (mem_sites.mp (hP hx)).1
  refine hi J K P A B hJ₀ hP₀ hsplit ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy
    have h0 : location (a i) x 0 = 0 := by simp [location,hP₀ x hx]
    have h1 : 0 ≤ location (a i) y 0 := hs.le.trans (hK y hy)
    calc
      s ≤ location (a i) y 0 := hK y hy
      _ = |location (a i) x 0-location (a i) y 0| := by
        rw [h0,zero_sub,abs_neg,abs_of_nonneg h1]
      _ ≤ _ := site_distance (a i) x y 0
  · intro j
    refine ⟨j.1,j.2.val,fun x hx => ?_⟩
    obtain ⟨hxP,hxline⟩ := hA.mp hx
    have hb := hM (mem_sites.mp (hP hxP)).2.1
    change |location (a i) x j.1.succ-j.2.val| ≤ b ∧
      |location (a i) x (1-j.1).succ| ≤ M
    rw [← coord_position,← coord_position]
    refine ⟨hxline.1.trans hwb,?_⟩
    generalize 1-j.1 = q
    fin_cases q
    · exact (Complex.abs_re_le_norm _).trans hb
    · exact (Complex.abs_im_le_norm _).trans hb
  · intro j x hx y hy
    obtain ⟨hxP,hxs⟩ := hA.mp hx
    obtain ⟨q,hq⟩ := strip_exterior hd.le hwd (hface' j) hxs
      (mem_sites.mp (hP hxP)).2.1 (mem_sites.mp (hJ hy)).2
    rw [coord_position,coord_position] at hq
    exact hq.trans (site_distance (a i) x y q.succ)
  · intro j k hj x hx y hy
    obtain ⟨q,hq⟩ := strip_pair hwd (hcenter j k hj) (hA.mp hx).2 (hA.mp hy).2
    rw [coord_position,coord_position] at hq
    exact hq.trans (site_distance (a i) x y q.succ)
  · intro j x hx y hy
    obtain ⟨hxP,hxs⟩ := hB.mp hx
    obtain ⟨hyP,hys⟩ := hB.mp hy
    exact lattice_crossing hd.le hwd (hP₀ x hxP) (hP₀ y hyP) hxs hys

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Slit
end
