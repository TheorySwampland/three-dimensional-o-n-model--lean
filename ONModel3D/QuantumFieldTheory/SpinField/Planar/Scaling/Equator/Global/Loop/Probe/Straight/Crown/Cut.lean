module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Far
public import UniqueCFT.Entropy.Inner.Crown.Average

/-! Simultaneous bounds for the guards, bands and discarded wings. -/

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

theorem cut (hc : g.Track n N b e) (h : Tube.Box S U R) (hs : SiteBound S M)
    (hC : 0 ≤ C) (hw : Tube.Box.Bound U R ω C d) :
    ∀ᶠ k in atTop, ConditionalCut (U k) (R k) (clip (U k) (position ω) (g.wing false)) (clip (U k) (position ω) (g.wing true))
      (clip (U k) (position ω) g.joint) (clip (U k) (position ω) (g.keep false)) (clip (U k) (position ω) (g.keep true))
      (clip (U k) (position ω) (g.guard false)) (clip (U k) (position ω) (g.guard true))
      (fun j => clip (U k) (position ω) (g.band false j)) (fun j => clip (U k) (position ω) (g.band true j)) (charge n M C d) := by
  have hn : 1 ≤ n := le_trans (by decide) hc.large
  have hg (i : Bool) := (local_guard hc i).budget hn h hs hC hw
  have hb (i j : Bool) := (local_band hc i j).budget hn h hs hC hw
  filter_upwards [hg false,hg true,eventually_all.mpr (hb false),eventually_all.mpr (hb true),
    (local_inner hc).budget hn h hs hC hw,(local_outer hc).reverse hn h hs hC hw]
    with k hf ht hbf hbt hi ho
  refine ⟨sub _ _ _,sub _ _ _,sub _ _ _,Rectangle.disjoint _ _ (g.wings_disjoint false),
    Rectangle.disjoint _ _ (g.wing_joint false),Rectangle.disjoint _ _ (g.wing_joint true),?_,?_,
    Rectangle.disjoint _ _ g.guard_disjoint,Rectangle.mono _ _ (fun _ hz => hz.1),Rectangle.mono _ _ (fun _ hz => hz.1),
    fun _ => Rectangle.mono _ _ (g.band_keep _ _),fun _ => Rectangle.mono _ _ (g.band_keep _ _),
    ?_,?_,?_,?_,?_,?_⟩
  · rw [← clip_union,← clip_union,← clip_compl]
    exact Rectangle.mono _ _ (g.guard_exterior false)
  · rw [← clip_union,← clip_union,← clip_compl]
    exact Rectangle.mono _ _ (g.guard_exterior true)
  · rw [← clip_union]
    exact hf
  · rw [← clip_union]
    exact ht
  · intro j
    rw [← clip_union,← clip_compl]
    exact hbf j
  · intro j
    rw [← clip_union,← clip_compl]
    exact hbt j
  · simp only [← clip_union,← clip_sdiff]
    exact hi
  · simp only [← clip_union,← clip_sdiff]
    exact ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
