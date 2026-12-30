module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A long history whose large local likelihood ratios are few. The
small ratios may be as many as the steps, the large ones only have to
be below a second threshold. The final contrast is small outside the
mass of the steps above the second threshold, of the crowded histories
and of the screening errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Meet Meet.Sparse
open scoped Classical

namespace Area

/-- Histories with more than K steps above the first threshold. -/
def crowded (F : History) (u : ℝ) (K : ℕ) : Finset F.law.Ω :=
  F.law.atoms.filter fun x => K < ((range F.length).filter fun i => ¬ (F.step i).good u x).card

theorem total_le {F : History} {u v : ℝ} {K : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v) {x : F.law.Ω}
    (hx : x ∈ F.good v) (hc : x ∉ crowded F u K) :
    |F.total x| ≤ F.length*(2*u) + K*(2*v) := by
  obtain ⟨hm,hs⟩ := mem_filter.mp hx
  let J := (range F.length).filter fun i => ¬ (F.step i).good u x
  have hJ : (J.card:ℝ) ≤ K := Nat.cast_le.mpr (not_lt.mp fun h => hc (mem_filter.mpr ⟨hm,h⟩))
  have h (i : ℕ) (hi : i ∈ range F.length) :
      |(F.step i).increment x| ≤ 2*u + if i ∈ J then 2*v else 0 := by
    by_cases hg : (F.step i).good u x
    · refine ((F.step i).log_increment hm hg).2.2.2.trans (le_add_of_nonneg_right ?_)
      split_ifs
      · positivity
      · exact le_rfl
    · rw [ite_eq_left (mem_filter.mpr ⟨hi,hg⟩)]
      exact ((F.step i).log_increment hm (hs i (mem_range.mp hi))).2.2.2.trans
        (le_add_of_nonneg_left (by positivity))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_filter]
  refine add_le_add le_rfl ?_
  have hs : (range F.length).filter (· ∈ J) = J := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [hs,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hJ (by positivity)

private theorem contrast_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    |contrast p q| ≤ |p/q-1| := by
  have h : p/q-1 = (p-q)/q := by rw [sub_div,div_self hq.ne']
  rw [contrast,h,abs_div,abs_div,abs_of_pos (add_pos hp hq),abs_of_pos hq]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hq (le_add_of_nonneg_left hp.le)

theorem bad {F : History} {u v b c η ε δ D t : ℝ} {K : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hshield : F.Shield ε) (hcrowd : ∑ x ∈ crowded F u K, (F.law.p x + F.law.q x) ≤ c)
    (hloc : ∀ i < F.length, (F.step i).joint.data.mass v ≤ b ∧ (F.step i).prior.data.mass v ≤ b)
    (hη : F.length*(2*u) + K*(2*v) ≤ η) (hη' : η ≤ 1/4) (hδ : 0 < δ) (hd : δ ≤ 1/16)
    (htv : F.length*(2*ε) ≤ δ*D) (ht : 2*(η+12*δ) ≤ t) :
    badMass F.law t ≤ (F.length*(2*b) + c + 6*D)/2 := by
  let H := F.good v \ crowded F u K
  have hH : H ⊆ F.law.atoms := sdiff_subset.trans (F.subset v)
  have hn (x : F.law.Ω) (hx : x ∈ F.law.atoms) : 0 ≤ F.law.p x + F.law.q x :=
    add_nonneg (F.law.left x hx) (F.law.right x hx)
  have hbad : ∑ x ∈ F.law.atoms \ H, (F.law.p x + F.law.q x) ≤ F.length*(2*b) + c := by
    have hs : F.law.atoms \ H ⊆ (F.law.atoms \ F.good v) ∪ crowded F u K := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      rw [mem_union]
      by_cases h : x ∈ crowded F u K
      · exact .inr h
      · exact .inl (mem_sdiff.mpr ⟨h₁,fun hg => h₂ (mem_sdiff.mpr ⟨hg,h⟩)⟩)
    have hsub : (F.law.atoms \ F.good v) ∪ crowded F u K ⊆ F.law.atoms :=
      union_subset sdiff_subset (filter_subset _ _)
    refine (sum_le_sum_of_subset_of_nonneg hs fun x hx _ => hn x (hsub hx)).trans ?_
    have h₁ := sum_union_inter (s₁ := F.law.atoms \ F.good v) (s₂ := crowded F u K)
      (f := fun x => F.law.p x + F.law.q x)
    have h₂ : 0 ≤ ∑ x ∈ (F.law.atoms \ F.good v) ∩ crowded F u K, (F.law.p x + F.law.q x) :=
      sum_nonneg fun x hx => hn x (mem_sdiff.mp (mem_inter.mp hx).1).1
    linarith only [h₁,h₂,hcrowd,F.bad_mass hloc]
  have hr (x) (hx : x ∈ H) : LocalRatio (F.p x) (F.q x) η := by
    obtain ⟨hg,hc⟩ := mem_sdiff.mp hx
    obtain ⟨hp,hq,he,_⟩ := F.log_sum hg
    exact .inr ⟨hp,hq,he.symm ▸ (total_le hu hv hg hc).trans hη⟩
  obtain ⟨g,hg,hm,he⟩ := common hH F.law.left F.law.right hbad hr hη' hδ hd
    (hshield.variation_sum.trans htv)
  have hs : F.law.atoms.filter (fun x => t < |contrast (F.law.p x) (F.law.q x)|) ⊆
      F.law.atoms \ g := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨h₁,fun hxg => ?_⟩
    obtain ⟨hp,hq,_,h₃⟩ := he x hxg
    exact h₂.not_ge ((contrast_ratio hp hq).trans (h₃.trans ht))
  unfold badMass
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  exact (sum_le_sum_of_subset_of_nonneg hs fun x hx _ => hn x (mem_sdiff.mp hx).1).trans hm

end Area

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
