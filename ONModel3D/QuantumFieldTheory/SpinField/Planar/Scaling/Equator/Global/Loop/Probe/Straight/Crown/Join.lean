module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Frame

/-! Open the central patch first. The two endpoint groups then give the
two remaining disk observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter MeasureTheory
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Crown.Layout
open UniqueCFT.Entropy UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Polygon UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse

variable {g : UniqueCFT.Geometry.Crown.Layout} {n : ℕ} {N b e : ℝ} {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {A B D : Set ℂ}

private theorem initial {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {p : ι → ℂ} (h : g.Split A B D) (hl : Law U S) (hc : Budget U S (clip U p g.opening)
      (clip U p (A ∪ B)ᶜ) e) :
    cmi (S ∅) (clip U p A) (clip U p B) (clip U p D) ≤
      cmi (S ∅) (clip U p (g.wing false)) (clip U p g.joint)
        (clip U p (g.wing true)) + e := by
  have hh : Budget U S (clip U p g.opening) (U \ (clip U p A ∪ clip U p B)) e := by
    rw [← clip_union,← clip_compl]
    exact hc
  have ha := Rectangle.mono U p h.inlet
  have hd := Rectangle.mono U p h.outlet
  have he := Rectangle.disjoint U p (g.wings_disjoint false)
  have ho := Rectangle.opening hl (sub _ _ _) (sub _ _ _)
    (sub _ _ _) (Rectangle.mono U p (g.opening_patch.trans h.patch)) (he.mono ha hd)
    (Rectangle.disjoint U p h.left) (Rectangle.disjoint U p h.right) hh
  refine ho.trans (add_le_add ?_ le_rfl)
  apply move_condition (hl.submodular ∅ (Finset.empty_subset _)) ha hd _ _ he
  · rw [← clip_sdiff]
    exact Rectangle.mono _ _ h.bridge
  · rw [← clip_sdiff,← clip_union,← clip_union]
    exact Rectangle.mono _ _ h.remaining

theorem finite (hc : g.Track n N b e) (hg : g.Split A B D) (h : Tube.Box S U R) (hs : SiteBound S M)
    (hC : 0 ≤ C) (hw : Tube.Box.Bound U R ω C d) :
    ∀ᶠ k in atTop, cmi (R k ∅) (clip (U k) (position ω) A) (clip (U k) (position ω) B)
      (clip (U k) (position ω) D) ≤ 14*charge n M C d +
      g.diskReading (U k) (position ω) (R k ∅) true +
      g.diskReading (U k) (position ω) (R k ∅) false := by
  have hn : 1 ≤ n := le_trans (by decide) hc.large
  have he : Localized n g.opening (A ∪ B)ᶜ := by
    obtain ⟨r,hr,c,hp,hq⟩ := local_opening hc
    exact ⟨r,hr,c,hp,fun z hz w hw => hq z hz w fun hw' => hw (.inr (hg.patch hw'))⟩
  filter_upwards [h.finite,cut hc h hs hC hw,he.budget hn h hs hC hw,
    (local_group hc).budget hn h hs hC hw] with k hl ht' hh hb
  have ho := initial hg hl hh
  have ht := hl.conditional_cut ht'
  simp only [group,clip_union] at hb
  have hf := hl.conditional_split_sharp _ _ _ _ _ _ hb
  let p := position ω
  have hm (i : Bool) : clip (U k) p (g.keep i) ∪ clip (U k) p (g.guard i) =
      clip (U k) p (g.endWing i true) ∪ clip (U k) p (g.endWing i false) := by
    rw [← clip_union,g.retained_split,clip_union]
  rw [hm,hm] at ht
  rw [joint,clip_union] at ht ho
  have hl' := hl.submodular ∅ (Finset.empty_subset _)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl
    (extend (g := g) hl' true)) (extend (g := g) hl' false))
  unfold endGap
  linarith only [ho,ht,hf]

theorem sample_bound (hc : g.Track n N b e) (hg : g.Split A B D) (h : Tube.Box S U R) (hs : SiteBound S M)
    (hC : 0 ≤ C) (hw : Tube.Box.Bound U R ω C d)
    (ha : Window A) (hb : Window B) (hd : Window D) :
    cmi S (sites ω A) (sites ω B) (sites ω D) ≤
      14*charge n M C d + g.sample S true ω + g.sample S false ω := by
  apply le_of_tendsto_of_tendsto (frame_limit h ha hb hd ω)
    (((frame_limit h (g.window_left true) (g.window_disk true)
      (g.window_right true) ω).const_add _).add
      (frame_limit h (g.window_left false) (g.window_disk false) (g.window_right false) ω))
  exact finite hc hg h hs hC hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
