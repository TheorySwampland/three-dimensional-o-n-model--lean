module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Geometry

/-! # The cost of the slit after one fixed two-cap measurement -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

/-- A thin column of unmeasured sites against sites a fixed distance away,
in the state after reading both circular caps with this column removed. -/
def Test (U : Finset Sweep.Site) (T : Finset Sweep.Site → Finset Sweep.Site → ℝ)
    (ω : Circle × ℂ) (r a e δ : ℝ) : Prop :=
  let Y := sites ω (prior r a e)
  ∀ P Q : Finset Sweep.Site, P ⊆ sites ω (seam r e) → P ⊆ U \ Y → Q ⊆ U \ Y →
    (∀ i ∈ P, ∀ j ∈ Q, a/8*r ≤ ‖position ω i - position ω j‖) → info T Y P Q ≤ δ

def Narrow (Λ : ℕ → Finset Sweep.Site) (R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ) :
    Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∀ δ > (0:ℝ),
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ r in atTop, ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
      Test (Λ n) (R n) ω r a e δ

theorem sample_bound (h : Box S Λ R) (hr : 0 < r) (ha : a ≤ l) (hl : l ≤ 1/2) (he : e ≤ a/8)
    (ht : ∀ᶠ n in atTop, Test (Λ n) (R n) ω r a e δ) :
    reading S (seam r e) (keep r e) (cap r l) ω ≤
      reading S (prior r a e) (seam r e ∪ rest r a e) (cap r l) ω + (δ + δ) := by
  have hb := window_lip r a e
  have ht' := window_core r a e
  have hy := window_prior r a e
  have hh := window_rest r a e
  have hg := window_cap r l
  have hx := window_seam r e
  have hw : Disjoint (seam r e) (prior r a e) :=
    disjoint_sdiff_self_left.mono_right inter_subset_left
  have hk : Disjoint (keep r e) (cap r l) := by
    have hd : keep r e ⊆ D r := union_subset inter_subset_left inter_subset_left
    exact disjoint_sdiff_self_right.mono_left hd
  have hm : Disjoint (seam r e) (rest r a e ∪ cap r l) :=
    disjoint_union_right.mpr ⟨disjoint_sdiff_self_left.mono_right sdiff_subset,
      disjoint_sdiff_self_right.mono_left sdiff_subset⟩
  have hn : Disjoint (prior r a e) (seam r e ∪ rest r a e ∪ cap r l) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨hw.symm,disjoint_sdiff_self_right⟩,hk.mono_left inter_subset_left⟩
  have ha₀ := sites_disjoint hx (hh.union hg) hm ω
  have hy₀ := sites_disjoint hy ((hx.union hh).union hg) hn ω
  rw [sites_union hh.bounded hg.bounded] at ha₀
  rw [sites_union (hx.union hh).bounded hg.bounded,
    sites_union hx.bounded hh.bounded] at hy₀
  have heq : sites ω (seam r e) = sites ω (lip r a e) ∪ sites ω (core r a e) :=
    by rw [← sites_union hb.bounded ht'.bounded,cover]
  unfold reading
  rw [← retain r a e,sites_union hh.bounded hy.bounded,
      sites_union hx.bounded hh.bounded,heq]
  rw [heq] at ha₀ hy₀
  refine Finite.limit h ha₀ (sites_disjoint hb ht' disjoint_sdiff_self_right ω)
    hy₀ (sites_disjoint hh hg (hk.mono_left sdiff_subset) ω) ?_
  filter_upwards [ht,h.grow.eventually_ge_atTop (sites ω (seam r e))] with n hm hn
  have hs : sites ω (seam r e) ⊆ Λ n \ sites ω (prior r a e) :=
    Finset.subset_sdiff.mpr ⟨hn,sites_disjoint hx hy hw ω⟩
  have hp := sites_mono hx.bounded (show lip r a e ⊆ seam r e from inter_subset_left) ω
  have hq := sites_mono hx.bounded (show core r a e ⊆ seam r e from sdiff_subset) ω
  rw [← heq]
  constructor
  · refine hm _ _ hp (hp.trans hs) Finset.sdiff_subset fun i hi j hj =>
      inner_lip hr ha hl he ((mem_sites hb.bounded).mp hi) ?_
    rw [← sites_union hx.bounded hg.bounded] at hj
    exact fun h' => h'.elim (fun hj' => (Finset.mem_sdiff.mp
      (Finset.mem_sdiff.mp hj).1).2 ((mem_sites hy.bounded).mpr hj'))
      fun hj' => (Finset.mem_sdiff.mp hj).2 ((mem_sites (hx.union hg).bounded).mpr hj')
  refine hm _ _ hq (hq.trans hs) Finset.sdiff_subset fun i hi j hj =>
    inner_core hr he ((mem_sites ht'.bounded).mp hi) ?_
  rw [← sites_union hx.bounded hh.bounded] at hj
  exact fun h' => h'.elim (fun hj' => (Finset.mem_sdiff.mp
    (Finset.mem_sdiff.mp hj).1).2 ((mem_sites hy.bounded).mpr hj'))
    fun hj' => (Finset.mem_sdiff.mp hj).2 ((mem_sites (hx.union hh).bounded).mpr hj')

theorem middle_le (h : Box S Λ R) (hr : 0 < r) (ha : a ≤ l) (hl : l ≤ 1/2) (he : e ≤ a/8)
    (ht : ∀ᵐ ω ∂law, ∀ᶠ n in atTop, Test (Λ n) (R n) ω r a e δ) :
    middle S r l e ≤ price S (prior r a e) (seam r e ∪ rest r a e) (cap r l) + (δ + δ) := by
  have hw := window_seam r e
  have hh := window_rest r a e
  have hy := window_prior r a e
  have hu := ht.mono fun _ hi => sample_bound h hr ha hl he hi
  unfold middle
  rw [← retain r a e] at hu ⊢
  exact average_le hw hh hy (window_cap ..) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
