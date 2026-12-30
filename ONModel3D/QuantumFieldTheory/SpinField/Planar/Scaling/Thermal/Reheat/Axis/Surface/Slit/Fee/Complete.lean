module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Slit.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Translates of a curved column can be spaced far enough apart
to pay for its information from a single planar bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Filter Finset StatisticalMechanics
open UniqueCFT.Entropy.Sweep
open Equator.Arm.Opening.Guard (Flat missing bounded spot mem_box mem_cube)
open Equator.Arm.Opening.Guard.Shift (plane mem_near mem_plane near_flat plane_flat short lattice_near)
open Equator.Loop.Time.Lower.Slit (Curve Column column_norm column_gap column_card)
open Guard (Dense Eventual information planar_bound cmi_fresh release swap successive)

def Complete (f : Curve) : Prop :=
  ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ Eventual fun β r =>
    ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ J P Q : Finset Site, Flat J → Flat P →
      (∀ x ∈ P, spot ω x ∈ Column f w r) →
      (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x - y‖ ≤ s*r → x ∈ J ∨ spot ω x ∈ Column f w r) →
      (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → information β J P Q ≤ ε


variable {s ε : ℝ}

private theorem planar (f : Curve) (hblock : Sheet.Block) (hd : Dense) (hs : 0 < s) (hs' : s ≤ 1)
    (hε : 0 < ε) : ∃ (w₀ : ℝ) (N : ℕ), 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → Eventual fun β r =>
      ∀ ω : Circle × ℂ, ω.2 ∈ UniqueCFT.Entropy.Sweep.cell →
        ∀ (A W : Finset Site) (M : ℕ), 8*r ≤ M → ⌈N*r⌉₊ ≤ M → A ⊆ W → Flat W → (∀ x ∈ W, spot ω x ∈ Column f w r) →
          information β (Equator.Arm.Opening.Guard.Shift.near A (s/2*r) M \ W) A (plane M \ Equator.Arm.Opening.Guard.Shift.near A (s/2*r) M) ≤ ε := by
  obtain ⟨C,_,hc⟩ := planar_bound hblock (K := 5) (show 0 < s/8 by positivity)
  obtain ⟨n,hn⟩ := exists_nat_ge (C/(ε/2))
  let m := n + 1
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr n.succ_pos
  have hCm : C ≤ m*(ε/2) := by
    refine ((div_le_iff₀ (half_pos hε)).mp hn).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n.le_succ) (half_pos hε).le
  let τ := s/(16*m)
  have hτ : 0 < τ := by positivity
  have hmτ : m*τ = s/16 := by
    unfold τ
    field_simp
  obtain ⟨η,N,hη,hD⟩ := hd 5 (τ/4) (ε/2) (by positivity) (half_pos hε)
  refine ⟨min (1/2) (min (τ/8) (η/(1000*m))),N,by positivity,fun w hw hw' => ?_⟩
  have w₁ : w ≤ 1/2 := hw'.trans (min_le_left _ _)
  have w₂ : w ≤ τ/8 := hw'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have w₃ : w*(1000*m) ≤ η := (le_div_iff₀ (by positivity)).mp
    (hw'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δ,hδ,hD⟩ := hD
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hc,hD,eventually_ge_atTop (2:ℝ),
    (tendsto_id.const_mul_atTop hw).eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop hτ).eventually_ge_atTop 32,
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 16] with r hc hD hr r₁ r₂ r₃ β hmass
  specialize hc β
  specialize hD β hmass
  replace r₁ : 1 ≤ w*r := r₁
  intro ω hω A W M hM hN hA hf hW
  have h₀ : 0 < r := by linarith only [hr]
  choose u hu₀ hu using fun i : ℕ => lattice_near ω ((i*(τ*r) : ℝ) : ℂ)
  have hR : ∀ y ∈ W, ‖y‖ ≤ 4*r := by
    intro y hy
    linarith only [bounded hω (hf y hy) (column_norm f h₀.le w₁ (hW y hy)),hr]
  have hk := column_card f hf hw (w₁.trans (by norm_num)) r₁ hW
  have h := Guard.Shift.collect β (C := C) (ε := ε/2) (M := M) (M' := M + ⌈r⌉₊) (m := m)
    (q := ⌈N*r⌉₊) hs hs' h₀ hf hA hR hM
    (by push_cast; exact add_le_add le_rfl (Nat.le_ceil r)) hu₀
    (fun i hi => short (hu₀ i) hi hτ h₀ hmτ r₃ (hu i 0)) hτ
    (fun i j hij x hx y hy => column_gap f hτ r₂ w₂ h₀ hu hW hij hx hy) hc
    (hN.trans (Nat.le_add_right _ _))
    (fun J U V hJ hU hq hn hv => hD J U V hJ hU (by
      refine (Nat.cast_le.mpr hq).trans ?_
      rw [Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left hk hm.le).trans ?_
      have h₁ := mul_le_mul_of_nonneg_right w₃ (sq_nonneg r)
      linarith only [h₁]) hn hv)
  refine le_of_mul_le_mul_left (h.trans ?_) hm
  linarith only [hCm]

theorem complete (f : Curve) (hblock : Sheet.Block) (hd : Dense) : Complete f := by
  intro s₀ ε hs₀ hε
  let s := min s₀ 1
  have hs : 0 < s := lt_min hs₀ zero_lt_one
  obtain ⟨w₀,N₁,hw₀,h₁⟩ := planar f hblock hd hs (min_le_right _ _) (half_pos hε)
  obtain ⟨η,N₂,hη,h₂⟩ := hd 4 s (ε/2) hs (half_pos hε)
  let w := min (1/2) (min w₀ (η/1000))
  have hw : 0 < w := by positivity
  have w₁ : w ≤ 1/2 := min_le_left _ _
  have w₂ : w*1000 ≤ η := (le_div_iff₀ (by norm_num)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨w,hw,?_⟩
  obtain ⟨δ,hδ,hD⟩ := (h₁ w hw ((min_le_right _ _).trans (min_le_left _ _))).and h₂
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hD,
    eventually_ge_atTop (2:ℝ),(tendsto_id.const_mul_atTop hw).eventually_ge_atTop 1]
    with r hD hr r₁ β hmass
  obtain ⟨h₁,h₂⟩ := hD β hmass
  replace r₁ : 1 ≤ w*r := r₁
  intro ω hω J P Q hJ hP hPW hnear hsep
  have h₀ : 0 < r := by linarith only [hr]
  have hsr : 0 < s*r := mul_pos hs h₀
  have hsr' : s*r ≤ r := mul_le_of_le_one_left h₀.le (min_le_right _ _)
  have hsr₀ : s*r ≤ s₀*r := mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le
  obtain ⟨M,hMJ,hM⟩ := ((eventually_subset_box J).and
    (eventually_ge_atTop (⌈8*r⌉₊ + ⌈N₁*r⌉₊ + ⌈N₂*r⌉₊))).exists
  have hM₀ : 8*r ≤ M := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  let A := P \ J
  let H := Equator.Arm.Opening.Guard.Shift.near A (s/2*r) M
  let W := H \ J
  let F := plane M \ H
  have hAP {x : Site} (hx : x ∈ A) : x ∈ P := (mem_sdiff.mp hx).1
  have hRA : ∀ y ∈ A, ‖y‖ ≤ 4*r := by
    intro y hy
    linarith only [bounded hω (hP y (hAP hy)) (column_norm f h₀.le w₁ (hPW y (hAP hy))),hr]
  have hmem {x : Site} : x ∈ H ↔ x 0 = 0 ∧ ∃ y ∈ A, ‖x - y‖ ≤ s/2*r :=
    mem_near hRA (by linarith only [hM₀,hsr',h₀])
  have hAH : A ⊆ H := fun x hx => hmem.mpr ⟨hP x (hAP hx),x,hx,by
    rw [sub_self,norm_zero]
    positivity⟩
  have hAW : A ⊆ W := fun x hx => mem_sdiff.mpr ⟨hAH hx,(mem_sdiff.mp hx).2⟩
  have hWf : Flat W := fun x hx => near_flat x (mem_sdiff.mp hx).1
  have hWc : ∀ x ∈ W, spot ω x ∈ Column f w r := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hx,y,hy,hd⟩ := hmem.mp hx
    exact (hnear x hx y (hAP hy) (by linarith only [hd,hsr₀,hsr])).resolve_left hn
  have hJF : J \ H ⊆ F := fun x hx =>
    mem_sdiff.mpr ⟨mem_plane.mpr ⟨mem_box.mp (hMJ (mem_sdiff.mp hx).1),hJ x (mem_sdiff.mp hx).1⟩,
      (mem_sdiff.mp hx).2⟩
  have hdis : Disjoint A (F ∪ (Q \ J)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hy with hy|hy
    · exact (mem_sdiff.mp hy).2 (hAH hx)
    have h := hsep x (hAP hx) x (mem_sdiff.mp hy).1
    rw [sub_self,norm_zero] at h
    linarith only [h,hsr₀,hsr]
  have hJH : J ∩ H = H \ W := by
    ext x
    rw [mem_inter]
    refine ⟨fun h => mem_sdiff.mpr ⟨h.2,fun hw => (mem_sdiff.mp hw).2 h.1⟩,fun h => ?_⟩
    obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h
    exact ⟨by_contra fun hn => h₄ (mem_sdiff.mpr ⟨h₃,hn⟩),h₃⟩
  rw [← cmi_fresh]
  refine (release β (A := H) (Q' := F ∪ (Q \ J)) subset_union_right
    (hJF.trans subset_union_left) hdis).trans ?_
  have hp := h₁ ω hω A W M hM₀ (by omega) hAW hWf hWc
  have hf : information β ((H \ W) ∪ F) A (Q \ J) ≤ ε/2 := by
    refine h₂ _ _ _ (fun x hx => ?_) (fun x hx => hP x (hAP hx)) ?_ hRA fun x hx y hy =>
      hsr₀.trans (hsep x (hAP hx) y (mem_sdiff.mp hy).1)
    · rcases mem_union.mp hx with hx|hx
      · exact near_flat x (mem_sdiff.mp hx).1
      exact plane_flat _ x (mem_sdiff.mp hx).1
    have hs : missing ((H \ W) ∪ F) 0 ⌈N₂*r⌉₊ ⊆ W := by
      intro x hx
      obtain ⟨h₃,h₄,h₅⟩ := mem_filter.mp hx
      rw [mem_cube,sub_zero] at h₃
      have hz : x ∈ plane M := mem_plane.mpr ⟨h₃.trans (Nat.cast_le.mpr (by omega)),h₄⟩
      rw [mem_union,not_or] at h₅
      have hH : x ∈ H := by
        by_contra hn
        exact h₅.2 (mem_sdiff.mpr ⟨hz,hn⟩)
      by_contra hn
      exact h₅.1 (mem_sdiff.mpr ⟨hH,hn⟩)
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ((column_card f hWf hw (w₁.trans (by norm_num)) r₁ hWc).trans ?_)
    have h₃ := mul_le_mul_of_nonneg_right w₂ (sq_nonneg r)
    linarith only [h₃]
  rw [hJH,swap,successive,swap β _ F A,swap β _ (Q \ J) A]
  linarith only [hp,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
