module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Collar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Above the first moment, both collar roofs and the information
density between the two collars use a common exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter MeasureTheory Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Arm.Opening.Guard (Flat cells point_cells cell_mem sheets cell_near moment_sum
  point_swap bounded spot_place spot_le flat_box flat_flat flat_mem)
open Equator.Plane (layer place)
open Equator.Prior (flat point)
open Equator.Loop.Time.Lower.Contact (collar collarRoof collar_subset collar_cut near_target
  target_subset_sdiff collars_separated)
open Guard (Local cell_moment excess_moment)
open scoped Classical

variable {β : Length.Band}

private theorem positive_moment {p C l : ℝ} {n K : ℕ} {P Q : Finset QFTModel.ONModel3D.Site}
    (h : Local β p C) (hp : 1 < p) (hC : 0 ≤ C) (hl : 1 ≤ l)
    (hm : 2*l * Thermal.m β ≤ 1)
    (hP : P ⊆ box n) (hQ : Q ⊆ box n)
    (hP₀ : Flat P) (hQ₀ : ∀ a ∈ P, ∀ b ∈ Q, 4*l < ‖a-b‖)
    (ha : ∀ a ∈ P, ‖a‖ ≤ K*l ∧ ‖a‖ + 16*l ≤ n) :
    (∫ σ, (max 0 (point (sample β n) ∅ P Q σ)) ^ p ∂(sample β n).toMeasure) ≤
      ((cells K).card * (1+C))^p := by
  obtain ⟨I,hI,hbound⟩ := point_cells (sample β n) ∅ P Q (cells K) (Equator.Arm.Opening.Guard.cell l)
    (fun a ha' => cell_mem (zero_lt_one.trans_le hl) (ha a ha').1) (Finset.disjoint_empty_right P)
  let f j := point (sample β n) (I j) (P.filter (Equator.Arm.Opening.Guard.cell l · = j)) Q
  have hf (j) (hj : j ∈ cells K) := by
    obtain ⟨_,hi',hd⟩ := hI j hj
    have hi : I j ⊆ P := by simpa only [Finset.empty_union] using hi'
    have hflat := sheets (X := (∅ : Finset Sweep.Site)) (n := n) (ρ := 0)
      (fun x hx => Or.inl (hP₀ x (hi hx)))
    refine cell_moment h hp hC hl hm (hi.trans hP) hflat ?_ ?_ hQ ?_ hd ?_
    · intro a ha' b hb'
      exact cell_near (zero_lt_one.trans_le hl)
        ((Finset.mem_filter.mp ha').2.trans (Finset.mem_filter.mp hb').2.symm)
    · exact fun a ha' => (ha a (Finset.mem_filter.mp ha').1).2
    · exact fun a ha' => hQ₀ a (Finset.mem_filter.mp ha').1
    exact Finset.disjoint_left.mpr fun b hb hi' =>
      (not_lt_of_ge (by rw [sub_self,norm_zero]; positivity)) (hQ₀ b (hi hi') b hb)
  exact moment_sum (cells K) f hp hC le_rfl (fun j hj => (hf j hj).1) (fun j hj => (hf j hj).2)
    (fun _ => le_max_left _ _) fun σ => (max_le (abs_nonneg _) (le_abs_self _)).trans (hbound σ)

private theorem roof_moment {p C s r : ℝ} {n K : ℕ} {ω : Circle × ℂ} {A : Finset Sweep.Site}
    (h : Local β p C) (hp : 1 < p) (hC : 0 ≤ C) (hl : 64 ≤ s*r)
    (hm : s*(r*Thermal.m β) ≤ 32) (hK : (4+s)*r ≤ K*(s/64*r))
    (hr : 3 ≤ r) (hn : (4+s)*r + 16*(s/64*r) ≤ n) (hA : A ⊆ layer n)
    (hbound : ∀ a ∈ A, ‖place a‖ ≤ 3*r + 2) :
    let Z := collar n ω (s*r) A
    (∫ σ, excess β n Z A (layer n \ (Z ∪ A)) (collarRoof n A (s*r)) σ ^ p ∂(sample β n).toMeasure) ≤
      ((2*(cells K).card : ℕ) * (1+C))^p := by
  dsimp only
  rcases A.eq_empty_or_nonempty with rfl | hA'
  · have he (σ : SpinConfiguration 2) (J P : Finset QFTModel.ONModel3D.Site) :
        point (sample β n) J ∅ P σ = 0 := by simp only [point,Finset.union_empty]; ring
    have he' (σ : SpinConfiguration 2) (J P : Finset QFTModel.ONModel3D.Site) :
        point (sample β n) J P ∅ σ = 0 := (point_swap (sample β n) J P ∅ σ).trans (he σ J P)
    simp only [Surface.excess,collarRoof,Finset.not_nonempty_empty,ite_false,
      show flat ∅ = ∅ by simp [flat],he,he',zero_div,add_zero,max_self,
      Real.zero_rpow (show p ≠ 0 by linarith only [hp]),integral_zero]
    positivity
  simpa [collarRoof,hA',show s*r/2 = s/2*r by ring] using
    excess_moment (ω := ω) h hp hC hl hm hK hr hn (collar_subset n ω (s*r) A)
      (target_subset_sdiff hA) hA' hbound (fun i hi a ha hd => near_target hi ha hd)

/-- For bounded sampled windows with fixed relative separation, both
roof kernels and the collars' information density have a uniform moment
above the first. The cut and the moment use the same finite free cube. -/
theorem collar_moments (hmom : Sheet.Moment) {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧ Guard.Eventual fun β N => ∀ᶠ n : ℕ in atTop,
      ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ A B : Finset Sweep.Site,
        A ⊆ layer n → B ⊆ layer n →
        (∀ a ∈ A ∪ B, ‖position ω a‖ ≤ k*N) →
        (∀ a ∈ A, ∀ b ∈ B, 4*(N*d) ≤ ‖position ω a - position ω b‖) →
        let Z := collar n ω (N*d) A
        let W := collar n ω (N*d) B
        Equator.Prior.Cut n Z A (layer n \ (Z ∪ A)) (collarRoof n A (N*d)) ∧
        Equator.Prior.Cut n W B (layer n \ (W ∪ B)) (collarRoof n B (N*d)) ∧
        (∫ σ, excess β n Z A (layer n \ (Z ∪ A)) (collarRoof n A (N*d)) σ ^ p ∂(sample β n).toMeasure) ≤ C^p ∧
        (∫ σ, excess β n W B (layer n \ (W ∪ B)) (collarRoof n B (N*d)) σ ^ p ∂(sample β n).toMeasure) ≤ C^p ∧
        (∫ σ, (max 0 (point (sample β n) ∅ (flat Z) (flat W) σ)) ^ p ∂(sample β n).toMeasure) ≤ C^p := by
  obtain ⟨p,C,hp,hC,h⟩ := hmom
  let s := d/(k+1)
  have hs : 0 < s := div_pos hd (by positivity)
  let K := ⌈(4+s)/(s/64)⌉₊
  let C' := (2*(cells K).card : ℕ) * (1+C)
  refine ⟨p,C',hp,by unfold C'; positivity,32/d,by positivity,?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop' (show 0 < k+1 by positivity)).eventually_ge_atTop 3,
    (tendsto_id.atTop_mul_const' hd).eventually_ge_atTop 64] with N hN hdN β hβ
  specialize h β
  let r := (k+1)*N
  have hr : 3 ≤ r := hN
  have hr₀ : 0 < r := by linarith only [hr]
  have he : N*d = s*r := by unfold s r; field_simp
  have h64 : 64 ≤ s*r := he ▸ hdN
  let l := s/64*r
  have hm : s*(r*Thermal.m β) ≤ 32 := by
    rw [← mul_assoc,← he,mul_comm N,mul_assoc]
    exact (le_div_iff₀' hd).mp hβ
  have hm' : 2*l*Thermal.m β ≤ 1 := by unfold l; linarith only [hm]
  have hL : 1 ≤ l := by unfold l; linarith only [h64]
  have hK : (4+s)*r ≤ K*l := by
    have h₁ : 4+s ≤ K*(s/64) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil ((4+s)/(s/64)))
    exact (mul_le_mul_of_nonneg_right h₁ hr₀.le).trans_eq (by unfold l; ring)
  filter_upwards [eventually_ge_atTop ⌈(4+s)*r + 16*l⌉₊] with n hn
  intro ω hω A B hA hB hsize hgap
  dsimp only
  simp only [he] at hgap ⊢
  have hn' : (4+s)*r + 16*l ≤ n := Nat.ceil_le.mp hn
  have hN₀ : 0 ≤ N := nonneg_of_mul_nonneg_right (zero_le_three.trans hr) (by positivity : 0 < k+1)
  have hnr : k*N ≤ r := by unfold r; nlinarith only [hN₀]
  have hsize' {a : Sweep.Site} (ha : a ∈ A ∪ B) : ‖place a‖ ≤ 3*r+2 := by
    apply (bounded hω rfl (K := k*N) (by rw [spot_place]; exact hsize a ha)).trans
    linarith only [hnr,hr]
  refine ⟨collar_cut hA (by linarith only [h64]),collar_cut hB (by linarith only [h64]),
    roof_moment (β := β) h hp hC h64 hm hK hr hn' hA (fun a ha => hsize' (Finset.mem_union_left _ ha)),
    roof_moment (β := β) h hp hC h64 hm hK hr hn' hB (fun a ha => hsize' (Finset.mem_union_right _ ha)),?_⟩
  let Z := collar n ω (s*r) A
  let W := collar n ω (s*r) B
  have hsr : 0 ≤ s*r := mul_nonneg hs.le hr₀.le
  have hdZW (a) (ha : a ∈ Z) (b) (hb : b ∈ W) : 4*l < ‖place a - place b‖ := by
    have hab := collars_separated (D := 2*(s*r)) hsr (fun a ha b hb =>
      (show 2*(s*r) + 2*(s*r) = 4*(s*r) by ring).symm ▸ hgap a ha b hb)
      (Finset.mem_union_left A ha) (Finset.mem_union_left B hb)
    have h₁ := spot_le ω (place a) (place b)
    rw [spot_place,spot_place] at h₁
    unfold l
    linarith only [hab,h₁,h64]
  have hz (a) (ha : a ∈ Z) : ‖place a‖ ≤ (4+s)*r := by
    obtain ⟨_,_,b,hb,hab⟩ := Finset.mem_filter.mp (show a ∈ collar n ω (s*r) A from ha)
    have hz₁ := norm_sub_norm_le (position ω a) (position ω b)
    have hz₂ := hsize b (Finset.mem_union_left _ hb)
    have hh : ‖position ω a‖ ≤ k*N + s*r := by linarith only [hab,hz₁,hz₂]
    have hbnd : ‖place a‖ ≤ k*N + s*r + 2 :=
      bounded hω rfl (by simpa only [spot_place] using hh)
    exact hbnd.trans (by rw [add_mul]; linarith only [hnr,hr])
  have hpos := positive_moment (β := β) h hp hC hL hm' (flat_box (collar_subset n ω (s*r) A))
    (flat_box (collar_subset n ω (s*r) B)) (flat_flat Z) (fun a ha b hb => by
      obtain ⟨i,hi,rfl⟩ := flat_mem.mp ha
      obtain ⟨j,hj,rfl⟩ := flat_mem.mp hb
      exact hdZW i hi j hj) (fun a ha => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp ha
    exact ⟨(hz i hi).trans hK,(add_le_add (hz i hi) (le_refl (16*l))).trans hn'⟩)
  refine hpos.trans (rpow_le_rpow (by positivity) ?_ (zero_lt_one.trans hp).le)
  unfold C'
  push_cast
  nlinarith only [show 0 ≤ ((cells K).card : ℝ) by positivity,
    mul_nonneg (show 0 ≤ ((cells K).card : ℝ) by positivity) hC]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
