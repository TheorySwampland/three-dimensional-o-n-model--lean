module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Cost
import Mathlib.Tactic.Linarith

/-! The straight bar fits inside a centered frame with the same side walls.
For a deep frame its two buffers are contained in the bottom and the
unused top of the rectangle. The two moving faces then exhaust the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b R e L H : ℝ}

private def centered (L e : ℝ) : Frame := ⟨.east,.north,0,0,L,e,0⟩

private theorem lower_subset (hp : 0 < e) (hH : 8*L ≤ H) :
    (centered L e).lower ∪ Depth.extra (centered L e) H ⊆ bottom (2*L) H := by
  intro z hz
  simp only [Frame.lower,Frame.zone,Depth.extra,Depth.span,Frame.x,Frame.y,
    centered,along,rise,sub_zero,Pi.zero_apply,mem_union,mem_inter_iff,Set.mem_sdiff,
    mem_ofPred_eq] at hz
  rcases hz with ⟨⟨⟨hx,hy⟩,hs⟩,_⟩ | ⟨⟨hx,ht,hs⟩,_⟩
  · exact ⟨⟨hx,hy.trans_le hH⟩,hs⟩
  have hn : z.im < 0 := by linarith only [hs,hp]
  exact ⟨⟨hx,by rw [abs_of_neg hn]; linarith only [ht]⟩,hn⟩

private theorem upper_subset (hl : R ≤ L) (hp : 0 < e) (hH : 8*L ≤ H) :
    (centered L e).upper ∪ Depth.extra (Depth.reverse (centered L e)) H ⊆
      top (2*L) H \ bar R e := by
  intro z hz
  simp only [Frame.upper,Frame.zone,Frame.band,Depth.extra,Depth.span,Depth.reverse,Frame.x,
    Frame.y,centered,along,rise,neg_zero,sub_zero,Pi.zero_apply,mem_union,mem_inter_iff,
    Set.mem_sdiff,mem_ofPred_eq] at hz
  rcases hz with ⟨⟨⟨hx,hy⟩,hs⟩,hn⟩ | ⟨⟨hx,ht,hs⟩,_⟩
  · refine ⟨⟨⟨hx,hy.trans_le hH⟩,hs⟩,fun h => hn ⟨⟨hx,hy⟩,h.1.trans_le hl,?_⟩⟩
    rw [abs_of_nonneg hs]
    exact h.2.2
  have hn : 0 ≤ z.im := by linarith only [hs,hp]
  exact ⟨⟨⟨hx,by rw [abs_of_nonneg hn]; linarith only [ht]⟩,hn⟩,
    fun h => by linarith only [h.2.2,hs,hp]⟩

private theorem finite (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : 0 < e) (hl : R ≤ L) (hw : e ≤ L/1000) (hH : 8*L ≤ H) :
    Pairing.full S R e + Pairing.cover S R e ≤ Depth.value S (centered L e) H := by
  let F := centered L e
  have hm : Measurable F.graph := measurable_const
  have hx : bar R e ⊆ F.band := by
    rintro z ⟨hx,hy,hz⟩
    change |z.re| < R at hx
    have hs : |z.im| < e := by rwa [abs_of_nonneg hy]
    simp only [Frame.band,Frame.zone,Frame.x,Frame.y,F,centered,rise,along,
      sub_zero,Pi.zero_apply,mem_inter_iff,mem_ofPred_eq]
    exact ⟨⟨by linarith only [hx,hl,hp,hw],by linarith only [hs,hp,hw]⟩,hx.trans_le hl,hs⟩
  have h₁ := lower_subset hp hH
  have h₂ := upper_subset hl hp hH
  refine (Pairing.full_add_cover_le he R e (2*L) H).trans
    (Step.compare hs.submod he (window_bar ..) (F.window_band hm) (window_bottom ..)
      ((window_top ..).sdiff (window_bar ..))
      ((F.window_lower hm).union (Depth.extra_window ..))
      ((F.window_upper hm).union (Depth.extra_window ..)) ?_ ?_ ?_ ?_ ?_ hx ?_ h₁ h₂)
  · exact disjoint_left.mpr fun z hx hy => (show 0 ≤ z.im from hx.2.1).not_gt hy.2
  · exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  · exact disjoint_left.mpr fun z hx hy => (show 0 ≤ z.im from hy.1.2).not_gt hx.2
  · refine disjoint_left.mpr fun z hz h => ?_
    have hy := hz.2.2
    simp only [Frame.y,centered,rise,sub_zero,Pi.zero_apply] at hy
    rcases h with h | h
    · exact h.2 hz
    have he' := h.1.2.2
    change (centered L e).y z < -(6*e) at he'
    simp only [Frame.y,centered,rise,sub_zero] at he'
    linarith only [abs_lt.mp hy,hp,he']
  · refine disjoint_left.mpr fun z hz h => ?_
    rcases h with h | h
    · exact h.2 hz
    have he' := h.1.2.2
    have hy := hz.2.2
    change (Depth.reverse F).y z < -(6*e) at he'
    rw [Depth.reverse_y] at he'
    simp only [Frame.y,F,centered,rise,sub_zero,Pi.zero_apply] at hy he'
    linarith only [abs_lt.mp hy,hp,he']
  intro z hz
  have ha := hz.1
  change |F.x z| < 2*L ∧ |F.y z| < 8*L at ha
  simp only [Frame.y,Frame.x,F,centered,rise,along,sub_zero] at ha
  have ha' : z ∈ room (2*L) H := ⟨ha.1,ha.2.trans_le hH⟩
  by_cases hc : z ∈ bar R e
  · exact Or.inl (Or.inl hc)
  rcases lt_or_ge z.im 0 with hn|hn
  · exact Or.inl (Or.inr ⟨ha',hn⟩)
  exact Or.inr ⟨⟨ha',hn⟩,hc⟩

theorem compare (hs : StripEntropy S b) (he : ExteriorMonotone S) (_hf : Inner.FlipInvariant S)
    (hr : 0 < R) (hp : 0 < e) (hl : R ≤ L) (hw : e ≤ L/1000) :
    ∃ g : ℝ → ℝ, Front.Simple L e g ∧ Pairing.full S R e + Pairing.cover S R e ≤
      Front.action S L e g + Front.action S L e (Front.turn g) := by
  have hL := hr.trans_le hl
  have ht : Test (centered L e) := by
    refine ⟨hL,hp,show e ≤ L/8 by linarith only [hw,hL],0,?_,fun _ => ?_⟩
    · change |(0:ℝ)| ≤ 4*e
      rw [abs_zero]
      positivity
    split <;> rfl
  have hg := Front.simple ht
  refine ⟨_,hg,ge_of_tendsto ((Front.limit hs hL hp hg).add (Front.limit hs hL hp hg.turn)) ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*L))] with n hn
  have h := finite hs he hp hl hw hn
  rw [Front.value_eq hs.translate ht hn] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity
end
