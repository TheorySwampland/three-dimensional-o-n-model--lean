module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Motion
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! The two moving arcs advance together. If a vertical line changes
branches, use its intermediate point of contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

variable {p x : ℝ} {j : End}

theorem strict_front (hp : Small p) (hb : p ≤ 1/100000)
    (j : End) (hx : x ∈ Ioo 0 (2*p)) :
    StrictMonoOn (fun t => front t x) (range p j) := by
  intro t ht s hs hts
  apply strict hts (mul_pos (hp.positive ht) (hp.positive hs)) (by norm_num : 1/2 ≤ cos 0)
    _ _ _ (front_valid hp hb ht (Ioo_subset_Icc_self hx))
    (front_valid hp hb hs (Ioo_subset_Icc_self hx)) hx.1.ne'
  · simp; positivity
  · simp; positivity
  rw [abs_of_pos hx.1,abs_of_pos (hp.positive hs)]
  linarith only [hx.2,hb,(hp.radius hs).1]

theorem strict_back (hp : Small p) (hb : p ≤ 1/100000)
    (j : End) (hx : x ∈ Ioo 0 (2*p)) :
    StrictMonoOn (fun t => back p t x) (range p j) := by
  intro t ht s hs hts
  have hh : 0 < other p t * other p s := by
    cases j with
    | inner =>
      exact mul_pos_of_neg_of_neg (by linarith only [(negative hp ht).2])
        (by linarith only [(negative hp hs).2])
    | outer =>
      exact mul_pos (by linarith only [(positive hp ht).1])
        (by linarith only [(positive hp hs).1])
  have h₀ : 2*p ∈ Icc 0 (2*p) := ⟨hx.1.le.trans hx.2.le,le_rfl⟩
  have hold (u : ℝ) (hu : u ∈ range p j) : |other p u*sin (tilt p)| ≤ |other p u|/128 := by
    simpa only [sub_self,zero_add] using back_valid hp hb hu h₀
  have hm : |x-2*p| ≤ |other p s| := by
    rw [abs_of_neg (sub_neg.mpr hx.2)]
    linarith only [hx.1,hb,(other_size hp hs).1]
  have hd := strict (hp.other_mono j ht hs hts) hh
    (tilt_min hp) (hold _ ht) (hold _ hs) hm
    (back_valid hp hb ht (Ioo_subset_Icc_self hx))
    (back_valid hp hb hs (Ioo_subset_Icc_self hx)) (sub_ne_zero.mpr hx.2.ne)
  dsimp only [back]
  linarith only [hd]

theorem strict_profile (hp : Small p) (hb : p ≤ 1/100000)
    (j : End) (hx : x ∈ Ioo 0 (2*p)) :
    StrictMonoOn (fun t => profile p t x) (range p j) := by
  have hf := strict_front hp hb j hx
  have hg := strict_back hp hb j hx
  intro t ht s hs hts
  change profile p t x < profile p s x
  have hi : Icc t s ⊆ range p j := Icc_subset_Icc ht.1 hs.2
  have hc := (meet_continuous hp j).mono hi
  have hc' (u : ℝ) (hu : u ∈ Icc t s) (he : meet p u = x) :
      front u x = back p u x := he ▸ contact hp (hi hu)
  rcases le_or_gt x (meet p t) with ht'|ht' <;>
    rcases le_or_gt x (meet p s) with hs'|hs'
  · rw [profile_front ht',profile_front hs']
    exact hf ht hs hts
  · rw [profile_front ht',profile_back hp hs hs'.le]
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hts.le hc ⟨hs'.le,ht'⟩
    have h₁ : u < s := lt_of_le_of_ne hu.2 (by rintro rfl; exact hs'.ne he)
    exact (hf.monotoneOn ht (hi hu) hu.1).trans_lt
      ((hc' u hu he).trans_lt (hg (hi hu) hs h₁))
  · rw [profile_back hp ht ht'.le,profile_front hs']
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hts.le hc ⟨ht'.le,hs'⟩
    have h₁ : t < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact ht'.ne he)
    exact (hg ht (hi hu) h₁).trans_le
      ((hc' u hu he).symm.trans_le (hf.monotoneOn (hi hu) hs hu.2))
  rw [profile_back hp ht ht'.le,profile_back hp hs hs'.le]
  exact hg ht hs hts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
