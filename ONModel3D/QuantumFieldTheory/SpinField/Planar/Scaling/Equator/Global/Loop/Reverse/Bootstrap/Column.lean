module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Column.Record
import Mathlib.Tactic.Linarith

/-! # A fixed cost for a column of the conditioning disk

All three rectangles have a positive relative separation fixed before
the radius tends to infinity. This suffices for a bound with a small
coefficient in front of the varying band price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap.Column

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse Arm.Slot Arm.Buffer Arm.Opening

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {C d a l r e : ℝ} {ω : Circle × ℂ} {z : ℂ}

variable {X Y : Set ℂ} {U : Finset Sweep.Site}

private theorem outside (hx : Sweep.Window X) (hy : Sweep.Window Y) {j : Sweep.Site}
    (hj : j ∈ (U \ sites ω X) \ sites ω Y) :
    position ω j ∉ X ∪ Y := by
  obtain ⟨hj,hy'⟩ := Finset.mem_sdiff.mp hj
  exact fun h => h.elim (fun h => (Finset.mem_sdiff.mp hj).2 ((mem_sites hx.bounded).mpr h))
    (fun h => hy' ((mem_sites hy.bounded).mpr h))

theorem Layout.sample (g : Layout r a l e) (h : Tube.Box S Λ R) (hc : 0 ≤ C)
    (hw : Tube.Box.Bound Λ R ω C d) (hd : d ≤ e*r) :
    reading S (seam r e) (rest r a e ∪ prior r a e) (cap r l) ω ≤
      reading S (prior r a e) (seam r e ∪ rest r a e) (cap r l) ω +
        (2*amount C e + 2*amount C e) := by
  have hb := window_lip r a e
  have ht := window_core r a e
  have hy := window_prior r a e
  have hh := window_rest r a e
  have hg := window_cap r l
  have hx := window_seam r e
  have hw' : Disjoint (seam r e) (prior r a e) :=
    disjoint_sdiff_self_left.mono_right inter_subset_left
  have hk : Disjoint (keep r e) (cap r l) := disjoint_sdiff_self_right.mono_left
    (union_subset inter_subset_left inter_subset_left)
  have hm : Disjoint (seam r e) (rest r a e ∪ cap r l) :=
    disjoint_union_right.mpr ⟨disjoint_sdiff_self_left.mono_right sdiff_subset,
      disjoint_sdiff_self_right.mono_left sdiff_subset⟩
  have hn : Disjoint (prior r a e) (seam r e ∪ rest r a e ∪ cap r l) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨hw'.symm,disjoint_sdiff_self_right⟩,hk.mono_left inter_subset_left⟩
  have ha₀ := sites_disjoint hx (hh.union hg) hm ω
  have hy₀ := sites_disjoint hy ((hx.union hh).union hg) hn ω
  have hq : sites ω (seam r e) = sites ω (lip r a e) ∪ sites ω (core r a e) :=
    by rw [← sites_union hb.bounded ht.bounded,cover]
  rw [sites_union hh.bounded hg.bounded,hq] at ha₀
  rw [sites_union (hx.union hh).bounded hg.bounded,
    sites_union hx.bounded hh.bounded,hq] at hy₀
  unfold reading
  rw [sites_union hh.bounded hy.bounded,sites_union hx.bounded hh.bounded,hq]
  refine Arm.Opening.Finite.limit h ha₀ (sites_disjoint hb ht disjoint_sdiff_self_right ω)
    hy₀ (sites_disjoint hh hg (hk.mono_left sdiff_subset) ω) ?_
  have h₁ : 4*(e*r) ∈ Icc (0:ℝ) (2*r) := by
    constructor <;> linarith only [g.thickness,g.control]
  have h₂ : 2*r-8*(e*r) ∈ Icc (0:ℝ) (2*r) := by
    constructor <;> linarith only [g.thickness,g.control]
  filter_upwards [h.finite,h.grow.eventually_ge_atTop (sites ω (prior r a e)),
    h.grow.eventually_ge_atTop (sites ω (seam r e)),
    g.paid hc hw hd (r-4*(e*r)) h₁,g.paid hc hw hd (-r) h₁,
    g.paid hc hw hd (-r+4*(e*r)) h₂] with n hT hY hX htop hbot hmid
  have hs : sites ω (seam r e) ⊆ Λ n \ sites ω (prior r a e) :=
    Finset.subset_sdiff.mpr ⟨hX,sites_disjoint hx hy hw' ω⟩
  have hp := sites_mono hx.bounded (show lip r a e ⊆ seam r e from inter_subset_left) ω
  have h₃ := sites_mono hx.bounded (show core r a e ⊆ seam r e from sdiff_subset) ω
  rw [← hq]
  constructor
  · refine g.ends hT hY (hp.trans hs) Finset.sdiff_subset
      (disjoint_sdiff_self_right.mono_left (hp.trans Finset.subset_union_left))
      (fun _ hi => (mem_sites hb.bounded).mp hi) (fun _ hj => ?_) htop hbot
    rw [← sites_union hx.bounded hg.bounded] at hj
    exact outside hy (hx.union hg) hj
  have h₄ : 0 ≤ amount C e := by have := g.width; unfold amount; positivity
  refine le_trans (hmid hY (h₃.trans hs) Finset.sdiff_subset
    (disjoint_sdiff_self_right.mono_left (h₃.trans Finset.subset_union_left))
    (fun _ hi => g.core_in ((mem_sites ht.bounded).mp hi)) (fun _ hj => ?_)) ?_
  · rw [← sites_union hx.bounded hh.bounded] at hj
    exact g.core_out (outside hy (hx.union hh) hj)
  exact le_mul_of_one_le_left h₄ one_le_two

theorem Layout.middle (g : Layout r a l e) (h : Tube.Box S Λ R) (hc : 0 ≤ C)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound Λ R ω C d) (hd : d ≤ e*r) :
    Arm.Buffer.middle S r l e ≤ Arm.Buffer.price S (prior r a e)
      (seam r e ∪ rest r a e) (cap r l) + (2*amount C e + 2*amount C e) := by
  unfold Arm.Buffer.middle
  rw [← retain r a e]
  exact Arm.Opening.average_le (window_seam ..) (window_rest ..) (window_prior ..)
    (window_cap ..) (hw.mono fun _ hi => g.sample h hc hi hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap.Column
end
