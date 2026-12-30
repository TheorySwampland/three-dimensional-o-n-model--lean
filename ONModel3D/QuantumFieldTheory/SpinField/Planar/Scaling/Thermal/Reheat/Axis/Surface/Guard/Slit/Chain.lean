module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Repeat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Chain rule along translated columns and the resulting bound for
one column. Only the common row law is used in the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Shift

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat missing spot Column)
open Equator.Arm.Opening.Guard.Shift
local notation "near" => Equator.Arm.Opening.Guard.Shift.near
open UniqueCFT.Entropy.Sweep
open Finset
open scoped Classical

section

variable {J D P G H : Finset Site}
    {A W : ℕ → Finset Site} {m : ℕ}

theorem cmi_empty (β : Band) (J G : Finset Site) :
    information β J ∅ G = 0 := by
  simp only [information,Detect.Displacement.Report.Layer.cmi,union_empty]
  ring

theorem chain (β : Band) (J G : Finset Site)
    (A : ℕ → Finset Site) (m : ℕ) :
    (∑ i ∈ range m, information β (J ∪ (range i).biUnion A) (A i) G) =
      information β J ((range m).biUnion A) G := by
  induction m with
  | zero => simp [cmi_empty]
  | succ m ih =>
    rw [sum_range_succ,ih,range_add_one,biUnion_insert,union_comm (A m),successive]

theorem exchange (β : Band) (h : Disjoint P D) :
    information β (J ∪ D) P G ≤ information β J P G + information β (J ∪ G) P D := by
  have h₁ := successive β J D G P
  have h₂ := successive β J G D P
  rw [union_comm G D] at h₂
  have h₃ := cmi_nonneg (J := J) β h
  rw [swap β J P D] at h₃
  rw [swap β (J ∪ D) P G,swap β J P G,swap β (J ∪ G) P D]
  linarith only [h₁,h₂,h₃]

theorem telescope (β : Band)
    (hA : ∀ i < m, A i ⊆ H) (hW : ∀ i < m, A i ⊆ W i)
    (hs : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (A j) (W i)) :
    (∑ i ∈ range m, information β (H \ W i) (A i) G) ≤
      information β (H \ (range m).biUnion W) ((range m).biUnion A) G +
        ∑ i ∈ range m, information β (known H A W m i ∪ G) (A i) (later H A W m i) := by
  rw [← chain,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hk : known H A W m i ⊆ H \ W i := by
    refine union_subset (sdiff_subset_sdiff (Subset.refl _) (subset_biUnion_of_mem W hi)) ?_
    refine biUnion_subset.mpr fun j hj => ?_
    have hj' := mem_range.mp hj
    exact subset_sdiff.mpr ⟨hA j (hj'.trans hi'),hs i hi' j (hj'.trans hi') hj'.ne'⟩
  have he : H \ W i = known H A W m i ∪ later H A W m i := (union_sdiff_of_subset hk).symm
  have hd : Disjoint (A i) (later H A W m i) :=
    disjoint_left.mpr fun x hx hy =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (hW i hi' hx)
  rw [he]
  exact exchange β hd

end

section

variable {A B J W : Finset Site}
    {x y u : Site} {ω : Circle × ℂ} {s t t' d r w R : ℝ} {M M' : ℕ}

theorem translated (β : Band) (hA : ∀ y ∈ A, ‖y‖ ≤ R)
    (hf : Flat A) (h : R + t ≤ M) (h' : R + t' ≤ M') (hM : M + d ≤ M') (hu : u 0 = 0)
    (hd : ‖u‖ ≤ d) (hd' : d ≤ t') (ht : t' + d ≤ t) :
    information β (near A t M \ W) A (plane M \ near A t M) ≤
      information β (near A t' M' \ move u W) (move u A) (plane M' \ near A t' M') := by
  rw [← translated_cmi β u]
  have hp {x : Site} (hx : x - u ∈ plane M) : x ∈ plane M' := by
    obtain ⟨h₁,h₂⟩ := mem_plane.mp hx
    rw [Pi.sub_apply,hu,sub_zero] at h₂
    refine mem_plane.mpr ⟨?_,h₂⟩
    have h₃ := norm_add_le (x - u) u
    rw [sub_add_cancel] at h₃
    linarith only [h₁,h₃,hd,hM]
  have he : move u (near A t M \ W) ∩ near A t' M' = near A t' M' \ move u W := by
    ext x
    rw [mem_inter,mem_shift,Finset.mem_sdiff,Finset.mem_sdiff,mem_shift]
    exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,
      fun hx => ⟨⟨near_shift hA h h' hu hd ht hx.1,hx.2⟩,hx.1⟩⟩
  rw [← he]
  refine release β (fun x hx => ?_) (fun x hx => ?_) (disjoint_left.mpr fun x hx hy => ?_)
  · obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (mem_shift.mp hx)
    exact Finset.mem_sdiff.mpr ⟨hp h₁,fun hn => h₂ (near_shift hA h h' hu hd ht hn)⟩
  · obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hp (mem_filter.mp (Finset.mem_sdiff.mp (mem_shift.mp h₁)).1).1,h₂⟩
  refine (Finset.mem_sdiff.mp hy).2 ((mem_near hA h').mpr ⟨?_,x - u,mem_shift.mp hx,?_⟩)
  · have h₁ := hf _ (mem_shift.mp hx)
    rwa [Pi.sub_apply,hu,sub_zero] at h₁
  rw [sub_sub_cancel]
  exact hd.trans hd'

end

variable {A H W : Finset Site}
    {x y : Site} {ω : Circle × ℂ} {s τ r w ε : ℝ} {m M q : ℕ}

/-- All translates together, for fixed lattice vectors. -/
theorem collect (β : Band) {C : ℝ} {M' : ℕ} {u : ℕ → Site}
    (hs : 0 < s) (hs' : s ≤ 1) (h₀ : 0 < r) (hf : Flat W) (hA : A ⊆ W)
    (hR : ∀ y ∈ W, ‖y‖ ≤ 4*r) (hM : 8*r ≤ M) (hM' : M + r ≤ M')
    (hu₀ : ∀ i, u i 0 = 0) (hu : ∀ i < m, ‖u i‖ ≤ s/8*r) (hτ : 0 < τ)
    (hg : ∀ i j, i ≠ j → ∀ x ∈ move (u i) W, ∀ y ∈ move (u j) W, τ/4*r ≤ ‖x - y‖)
    (hC : ∀ J P Q : Finset Site, Flat J → Flat P → (∀ x ∈ P, ‖x‖ ≤ 5*r) →
      (∀ x ∈ P, ∀ y ∈ Q, s/8*r ≤ ‖x - y‖) → information β J P Q ≤ C)
    (hq : q ≤ M')
    (hD : ∀ J U V : Finset Site, Flat J → Flat U → (missing J 0 q).card ≤ m*W.card →
      (∀ x ∈ U, ‖x‖ ≤ 5*r) → (∀ x ∈ U, ∀ y ∈ V, τ/4*r ≤ ‖x - y‖) → information β J U V ≤ ε) :
    m * information β (near A (s/2*r) M \ W) A (plane M \ near A (s/2*r) M) ≤ C + m*ε := by
  let H := near A (s/4*r) M'
  let B := fun i => move (u i) A
  let V := fun i => move (u i) W
  let G := plane M' \ H
  have hsr : 0 < s*r := mul_pos hs h₀
  have hsr' : s*r ≤ r := mul_le_of_le_one_left h₀.le hs'
  have hRA : ∀ y ∈ A, ‖y‖ ≤ 4*r := fun y hy => hR y (hA hy)
  have h₁ : 4*r + s/2*r ≤ M := by linarith only [hM,hsr',h₀]
  have h₂ : 4*r + s/4*r ≤ M' := by linarith only [hM,hM',hsr',hsr,h₀]
  have hflat (i) {X : Finset Site} (h : X ⊆ W) : Flat (move (u i) X) := by
    intro x hx
    have h := hf _ (h (mem_shift.mp hx))
    rwa [Pi.sub_apply,hu₀,sub_zero] at h
  have hsize {i : ℕ} (hi : i < m) {x : Site} (hx : x ∈ B i) : ‖x‖ ≤ 5*r := by
    have h := norm_add_le (x - u i) (u i)
    rw [sub_add_cancel] at h
    linarith only [h,hRA _ (mem_shift.mp hx),hu i hi,hsr',h₀]
  have hBV (i) : B i ⊆ V i := map_subset_map.mpr hA
  have hBH (i) (hi : i < m) : B i ⊆ H := by
    intro x hx
    refine (mem_near hRA h₂).mpr ⟨hflat i hA x hx,x - u i,mem_shift.mp hx,?_⟩
    rw [sub_sub_cancel]
    linarith only [hu i hi,hsr]
  have hdis (i j) (hij : i ≠ j) : Disjoint (B j) (V i) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := hg j i hij.symm x (hBV j hx) x hy
    rw [sub_self,norm_zero] at h
    exact h.not_gt (by positivity)
  have hone (i) (hi : i ∈ range m) :
      information β (near A (s/2*r) M \ W) A (plane M \ near A (s/2*r) M) ≤
        information β (H \ V i) (B i) G :=
    translated β hRA (fun x hx => hf x (hA hx)) h₁ h₂ (d := s/8*r)
      (by linarith only [hM',hsr',hsr,h₀]) (hu₀ i) (hu i (mem_range.mp hi))
      (by linarith only [hsr]) (by linarith only [hsr])
  have hfirst : information β (H \ (range m).biUnion V) ((range m).biUnion B) G ≤ C := by
    refine hC _ _ _ (fun x hx => near_flat x (Finset.mem_sdiff.mp hx).1) ?_ ?_ ?_
    · intro x hx
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
      exact hflat i hA x hx
    · intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact hsize (mem_range.mp hi) hx
    intro x hx y hy
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    have h₃ : s/4*r < ‖y - (x - u i)‖ := by
      by_contra hc
      exact hn ((mem_near hRA h₂).mpr ⟨(mem_plane.mp hy).2,_,mem_shift.mp hx,not_lt.mp hc⟩)
    have h₄ : y - (x - u i) = u i - (x - y) := by abel
    rw [h₄] at h₃
    linarith only [h₃,norm_sub_le (u i) (x - y),hu i (mem_range.mp hi)]
  have hsecond (i) (hi : i ∈ range m) :
      information β (known H B V m i ∪ G) (B i) (later H B V m i) ≤ ε := by
    refine hD _ _ _ ?_ (hflat i hA) ?_ (fun x hx => hsize (mem_range.mp hi) hx) ?_
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · rcases mem_union.mp hx with hx|hx
        · exact near_flat x (Finset.mem_sdiff.mp hx).1
        obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
        exact hflat j hA x hx
      exact plane_flat _ x (Finset.mem_sdiff.mp hx).1
    · exact (card_le_card (missing_known hq i)).trans (shifts_card u W m)
    intro x hx y hy
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hy,hi'⟩ := Finset.mem_sdiff.mp hy
    have h₃ : y ∈ (range m).biUnion V := by
      by_contra hc
      exact hn (mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy,hc⟩))
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h₃
    refine hg i j ?_ x (hBV i hx) y hj
    rintro rfl
    exact hi' hj
  have ht := telescope (G := G) β hBH (fun i _ => hBV i) fun i _ j _ hij => hdis i j hij
  have hl := sum_le_sum hone
  have hr := sum_le_sum hsecond
  rw [sum_const,card_range,nsmul_eq_mul] at hl hr
  linarith only [ht,hl,hr,hfirst]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Shift
end
