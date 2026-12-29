module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Column.Fees
public import UniqueCFT.Entropy.Inner.Far.Packing
import Mathlib.Tactic.Linarith

/-! The two guards, four bands, two remote pairs and four slot and disk
comparisons all use the same finite record at each large index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open Window.Pulse

open UniqueCFT.Entropy.Partition UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {P Q : Set ℂ}

open UniqueCFT.Entropy.Sweep.Inner.Far
open UniqueCFT.Entropy.Sweep.Inner.Far.Column

variable {g : UniqueCFT.Entropy.Sweep.Inner.Far.Column} {r e : ℝ}

open UniqueCFT.Entropy.Sweep.Inner.Polygon

theorem guarding (h : g.Valid) (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hc : Fees g r U R ω e) :
    ∀ᶠ k in atTop, ConditionalCut (U k) (R k)
      (clip (U k) (position ω) (g.wing r true)) (clip (U k) (position ω) (g.wing r false))
      (clip (U k) (position ω) (g.J r)) (clip (U k) (position ω) (g.keep r true))
      (clip (U k) (position ω) (g.keep r false)) (clip (U k) (position ω) (g.guard r true))
      (clip (U k) (position ω) (g.guard r false)) (fun i => clip (U k) (position ω) (g.band r true i))
      (fun i => clip (U k) (position ω) (g.band r false i)) e := by
  have hb (a i : Bool) := hc (h.band_fee r a i)
  filter_upwards [hc (h.guard_fee hr true),hc (h.guard_fee hr false),
    eventually_all.mpr (hb true),eventually_all.mpr (hb false),
    hc (h.far_inside hr hφ),hc (h.far_outside hr hφ)] with k ht hf hbt hbf hi ho
  refine ⟨sub _ _ _,sub _ _ _,sub _ _ _,Rectangle.disjoint _ _ (g.wing_disjoint r true),
    Rectangle.disjoint _ _ (g.wing_joint r true),Rectangle.disjoint _ _ (g.wing_joint r false),?_,?_,
    Rectangle.disjoint _ _ (h.guards_disjoint hr),Rectangle.mono _ _ (fun _ hz => hz.1),
    Rectangle.mono _ _ (fun _ hz => hz.1),fun i => Rectangle.mono _ _ (g.band_keep r _ i),
    fun i => Rectangle.mono _ _ (g.band_keep r _ i),?_,?_,?_,?_,?_,?_⟩
  · rw [← clip_union,← clip_union,← clip_compl]
    exact Rectangle.mono _ _ (h.guard_exterior hr true)
  · rw [← clip_union,← clip_union,← clip_compl]
    exact Rectangle.mono _ _ (h.guard_exterior hr false)
  · rw [← clip_union]
    exact ht
  · rw [← clip_union]
    exact hf
  · intro i
    rw [← clip_union,← clip_compl]
    exact hbt i
  · intro i
    rw [← clip_union,← clip_compl]
    exact hbf i
  · simp only [← clip_union,← clip_sdiff]
    exact hi
  · simp only [← clip_union,← clip_sdiff]
    exact ⟨ho.disjoint.symm,fun Z hZ => (info_symm _ _ _ _).trans_le (ho.bound Z hZ)⟩

private theorem opening_le {T : Finset Sweep.Site}
    {F : Finset Sweep.Site → Finset Sweep.Site → ℝ} {p : Sweep.Site → ℂ}
    (h : g.Valid) (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hl : Law T F) (he : Budget T F (clip T p (g.Hole r)) (clip T p (g.U r ∪ g.B r)ᶜ) e) :
    cmi (F ∅) (clip T p (g.U r)) (clip T p (g.B r)) (clip T p (g.outside r)) ≤
      cmi (F ∅) (clip T p (g.wing r true)) (clip T p (g.J r))
        (clip T p (g.wing r false)) + e := by
  have hx := Rectangle.mono T p (h.cut_active hr hφ)
  have hy := Rectangle.mono T p (h.cut_exterior hr hφ)
  have hd := Rectangle.disjoint T p (g.wing_disjoint r true)
  rw [clip_compl,clip_union] at he
  have hu : Disjoint (g.U r) (g.B r) := disjoint_left.mpr fun _ hz hw => hz.1.2 hw.1.2
  have hv : Disjoint (g.outside r) (g.B r) :=
    disjoint_left.mpr fun _ hz hw => hz (Or.inl (Or.inr hw))
  have ho := Rectangle.opening hl (sub _ _ _) (sub _ _ _) (sub _ _ _)
    (Rectangle.mono T p (h.hole_B hr hφ)) (hd.mono hx hy)
    (Rectangle.disjoint T p hu) (Rectangle.disjoint T p hv) he
  refine ho.trans (add_le_add ?_ le_rfl)
  apply move_condition (hl.submodular ∅ (Finset.empty_subset _)) hx hy _ _ hd
  · rw [← clip_sdiff]
    exact Rectangle.mono _ _ (fun _ hz => ⟨h.joint_B hr hφ hz,fun he => he.2 hz⟩)
  · rw [← clip_sdiff,← clip_union,← clip_union]
    exact Rectangle.mono _ _ (h.cut_cover r)

theorem finite_side (h : Tube.Box S U R) (hv : g.Valid) (hr : r ∈ Icc g.N (2*g.N))
    (hφ : g.φ = g.floorCurve) (hc : Fees g r U R ω e) :
    ∀ᶠ k in atTop, g.finiteSide r (U k) (position ω) (R k ∅) ≤ 16*e +
      (g.reading r false true (U k) (position ω) (R k ∅) +
        g.reading r false false (U k) (position ω) (R k ∅)) +
      (g.reading r true true (U k) (position ω) (R k ∅) +
        g.reading r true false (U k) (position ω) (R k ∅)) := by
  filter_upwards [h.finite,guarding hv hr hφ hc,hc (hv.hole_fee hr hφ),hc (hv.horizontal_fee hr),
    hc (hv.vertical_fee hr true),hc (hv.vertical_fee hr false)] with k hl ht hh hf hv₁ hv₂
  have hp : PureOn (R k ∅) (U k) := by simpa using hl.pure ∅ (Finset.empty_subset _)
  rw [hv.finiteSide_eq hr.1 hp]
  have hu := opening_le hv hr hφ hl hh
  have hb := hl.conditional_cut ht
  rw [← clip_union,← clip_union] at hb
  have ha := (hl.submodular ∅ (Finset.empty_subset _)).cmi_mono
    (B := clip (U k) (position ω) (g.J r))
    (Rectangle.mono (U k) (position ω) (hv.keep_fan hr hφ true))
    (Rectangle.mono (U k) (position ω) (hv.keep_fan hr hφ false))
    (Rectangle.disjoint (U k) (position ω) (hv.fan_disjoint hr))
  have hp' (i : Bool) : g.pairReading r i (U k) (position ω) (R k ∅) ≤
      g.reading r i true (U k) (position ω) (R k ∅) +
        g.reading r i false (U k) (position ω) (R k ∅) + e := by
    have hi : Budget (U k) (R k) (clip (U k) (position ω) (g.group r i true))
        (clip (U k) (position ω) (g.group r i false)) e := by
      cases i
      · exact hv₂
      exact hv₁
    simp only [group,clip_union] at hi
    simp only [pairReading,pair,clip_union,reading]
    exact hl.conditional_split_sharp _ _ _ _ _ _ hi
  rw [← group_pair,← group_pair] at hf
  simp only [clip_union] at hf
  have hd := hl.conditional_split_sharp _ _ _ _ _ _ hf
  simp only [fan,J,clip_union,pairReading] at hu hb ha hp' hd ⊢
  linarith only [hu,hb,ha,hd,hp' true,hp' false]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Column
end
