module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.PriceGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Narrow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slit

/-! The finite narrow readings reduce the averaged slit price to the price of the two full end caps. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Filter MeasureTheory Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Arm.Slot (D window_D)
open Arm.Opening (reading ends window_ends)
open Arm.Buffer (price cap window_cap)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r a e δ : ℝ} {ω : Circle × ℂ}

private theorem sample_bound (hν : IsFreeBoundaryState betaChi ν) (f : Curve)
    (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1/8) (he : e ≤ a/8)
    (ht : ∀ᶠ n in atTop, Test f n ω r a e δ) :
    reading (Plane.entropy ν) (seam f r e) (keep f r e) (cap r (1/2)) ω ≤
      reading (Plane.entropy ν) (prior f r a e) (seam f r e ∪ rest f r a e) (cap r (1/2)) ω + (δ + δ) := by
  have h := Plane.box hν
  have hb := window_lip f r a e
  have ht' := window_core f r a e
  have hy := window_prior f r a e
  have hh := window_rest f r a e
  have hg := window_cap r (1/2)
  have hx := window_seam f r e
  have hw : Disjoint (seam f r e) (prior f r a e) :=
    disjoint_sdiff_self_left.mono_right inter_subset_left
  have hk : Disjoint (keep f r e) (cap r (1/2)) := by
    have hd : keep f r e ⊆ D r := inter_subset_left
    exact disjoint_sdiff_self_right.mono_left hd
  have hm : Disjoint (seam f r e) (rest f r a e ∪ cap r (1/2)) :=
    disjoint_union_right.mpr ⟨disjoint_sdiff_self_left.mono_right sdiff_subset,
      disjoint_sdiff_self_right.mono_left sdiff_subset⟩
  have hn : Disjoint (prior f r a e) (seam f r e ∪ rest f r a e ∪ cap r (1/2)) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨hw.symm,disjoint_sdiff_self_right⟩,hk.mono_left inter_subset_left⟩
  have ha₀ := sites_disjoint hx (hh.union hg) hm ω
  have hy₀ := sites_disjoint hy ((hx.union hh).union hg) hn ω
  rw [sites_union hh.bounded hg.bounded] at ha₀
  rw [sites_union (hx.union hh).bounded hg.bounded,
    sites_union hx.bounded hh.bounded] at hy₀
  have heq : sites ω (seam f r e) = sites ω (lip f r a e) ∪ sites ω (core f r a e) :=
    by rw [← sites_union hb.bounded ht'.bounded,cover]
  unfold reading
  rw [← retain f r a e,sites_union hh.bounded hy.bounded,
      sites_union hx.bounded hh.bounded,heq]
  rw [heq] at ha₀ hy₀
  refine Arm.Opening.Finite.limit h ha₀ (sites_disjoint hb ht' disjoint_sdiff_self_right ω)
    hy₀ (sites_disjoint hh hg (hk.mono_left sdiff_subset) ω) ?_
  filter_upwards [ht,h.grow.eventually_ge_atTop (sites ω (seam f r e))] with n hm hn
  have hs : sites ω (seam f r e) ⊆ Plane.layer n \ sites ω (prior f r a e) :=
    Finset.subset_sdiff.mpr ⟨hn,sites_disjoint hx hy hw ω⟩
  have hp := sites_mono hx.bounded (show lip f r a e ⊆ seam f r e from inter_subset_left) ω
  have hq := sites_mono hx.bounded (show core f r a e ⊆ seam f r e from sdiff_subset) ω
  rw [← heq]
  constructor
  · refine hm _ _ hp (hp.trans hs) Finset.sdiff_subset fun i hi j hj =>
      inner_lip f hr ha ha' he ((mem_sites hb.bounded).mp hi) ?_
    rw [← sites_union hx.bounded hg.bounded] at hj
    exact fun h' => h'.elim (fun hj' => (Finset.mem_sdiff.mp
      (Finset.mem_sdiff.mp hj).1).2 ((mem_sites hy.bounded).mpr hj'))
      fun hj' => (Finset.mem_sdiff.mp hj).2 ((mem_sites (hx.union hg).bounded).mpr hj')
  refine hm _ _ hq (hq.trans hs) Finset.sdiff_subset fun i hi j hj =>
    inner_core f hr ha he ((mem_sites ht'.bounded).mp hi) ?_
  rw [← sites_union hx.bounded hh.bounded] at hj
  exact fun h' => h'.elim (fun hj' => (Finset.mem_sdiff.mp
    (Finset.mem_sdiff.mp hj).1).2 ((mem_sites hy.bounded).mpr hj'))
    fun hj' => (Finset.mem_sdiff.mp hj).2 ((mem_sites (hx.union hh).bounded).mpr hj')

private theorem prior_price (hν : IsFreeBoundaryState betaChi ν) (f : Curve) :
    price (Plane.entropy ν) (prior f r a e) (seam f r e ∪ rest f r a e) (cap r (1/2)) ≤
      price (Plane.entropy ν) (ends r a) (D r \ ends r a) (cap r (1/2)) := by
  have hD : seam f r e ∪ rest f r a e ⊆ D r :=
    union_subset sdiff_subset (sdiff_subset.trans inter_subset_left)
  have hcap : Disjoint (D r) (cap r (1/2)) := disjoint_sdiff_self_right
  have hCover : prior f r a e ∪ (seam f r e ∪ rest f r a e) = D r := by
    rw [union_comm,complete_cover]
  refine Arm.Slot.Step.compare (Plane.box hν).submod (Plane.box hν).exterior
    (window_prior f r a e) (window_ends r a) ((window_seam f r e).union (window_rest f r a e))
    (window_cap r (1/2)) ((window_D r).sdiff (window_ends r a)) (window_cap r (1/2))
    (disjoint_union_right.mpr ⟨disjoint_sdiff_self_right.mono_left inter_subset_left,
      disjoint_sdiff_self_right⟩)
    (hcap.mono_left (inter_subset_left.trans inter_subset_left)) (hcap.mono_left hD)
    disjoint_sdiff_self_right (hcap.mono_left inter_subset_left) inter_subset_right
    (by rw [hCover]; exact inter_subset_left.trans subset_union_left) ?_ Subset.rfl
  intro z hz
  by_cases hk : z ∈ keep f r e
  · exact Or.inr ⟨hk,fun h => hz.2 h.2⟩
  exact Or.inl ⟨hz.1,hk⟩

theorem price_bound (hν : IsFreeBoundaryState betaChi ν) (f : Curve)
    (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1/8) (he : e ≤ a/8)
    (ht : ∀ᵐ ω ∂Sweep.law, ∀ᶠ n in atTop, Test f n ω r a e δ) :
    price (Plane.entropy ν) (seam f r e) (keep f r e) (cap r (1/2)) ≤
      price (Plane.entropy ν) (ends r a) (D r \ ends r a) (cap r (1/2)) + (δ+δ) := by
  have hp := ht.mono fun _ h => sample_bound hν f hr ha ha' he h
  rw [← retain f r a e] at hp
  have hh := Arm.Opening.average_le (window_seam f r e) (window_rest f r a e)
    (window_prior f r a e) (window_cap r (1/2)) hp
  rw [retain] at hh
  exact hh.trans (add_le_add (prior_price hν f) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
