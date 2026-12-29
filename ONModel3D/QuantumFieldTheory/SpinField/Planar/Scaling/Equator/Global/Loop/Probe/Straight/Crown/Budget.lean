module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Cover
public import UniqueCFT.Entropy.Inner.Rectangle.Clip

/-! Read the occupied cells at two radii, allowing any incoming observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter MeasureTheory Finset
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.Half UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
open Window.Pulse

private theorem covered {V A B : Finset Sweep.Site} {F : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {J : Finset Disk} {e : ℝ}
    (hL : Law V F) (hA : A ⊆ V) (hB : B ⊆ V) (hab : Disjoint A B)
    (hj : ∀ z ∈ J, Radial.Tip.Ready V F ω e z.1 z.2 ∧ Radial.Tip.Ready V F ω e z.1 (2*z.2))
    (hq : ∀ z ∈ J, ∀ i ∈ B, 4*z.2 ≤ ‖position ω i - z.1‖)
    (hc : ∀ i ∈ A, ∃ z ∈ J, ‖position ω i - z.1‖ ≤ z.2) :
    Budget V F A B (J.card * (3*e)) := by
  let p := position ω
  have hg (z : Disk) (_ : z ∈ J) : guard p V A z ⊆ V :=
    (filter_subset _ _).trans sdiff_subset
  have he (z : Disk) (_ : z ∈ J) : inside p A z ⊆ A := filter_subset _ _
  have hs (z : Disk) (hz : z ∈ J) : Budget V F (guard p V A z) B e := by
    refine (hj z hz).2 _ _ (hg z hz) hB
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    linarith only [hq z hz i hi]
  have ht (z : Disk) (hz : z ∈ J) : Budget V F (inside p A z) (V \ (guard p V A z ∪ A)) e := by
    refine (hj z hz).1 _ _ ((he z hz).trans hA) sdiff_subset
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ?_)
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    have ha : i ∉ A := fun ha => hn (mem_union_right _ ha)
    exact le_of_not_gt fun hu =>
      hn (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,ha⟩,hu.le⟩))
  refine ⟨hab, fun Z hZ => ?_⟩
  have ha := hL.guards hZ hA hB J (guard p V A) hg
    (fun _ _ => disjoint_sdiff_self_left.mono_left (filter_subset _ _)) hs
  have hb := hL.cuts (union_subset hZ (biUnion_subset.mpr hg)) hA hB hab J (inside p A) he
    (fun _ hz => (subset_biUnion_of_mem (guard p V A) hz).trans subset_union_right) ht
  have hall : A ⊆ J.biUnion (inside p A) := by
    intro i hi
    obtain ⟨z,hz,hi'⟩ := hc i hi
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hi,hi'⟩⟩
  have hz : A \ (Z ∪ J.biUnion (guard p V A) ∪ J.biUnion (inside p A)) = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (hall.trans subset_union_right)
  unfold remaining at hb
  rw [hz] at hb
  have hzinfo (T W : Finset Sweep.Site) : info F W ∅ T = 0 := by simp [info,cmi]
  rw [hzinfo,zero_add] at hb
  unfold remaining at ha
  linarith only [ha,hb]

variable {S : Finset Sweep.Site → ℝ} {M C d : ℝ}
    {U : ℕ → Finset Sweep.Site} {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {P Q : Set ℂ} {n : ℕ}

def charge (n : ℕ) (M C d : ℝ) := 2*count n*(3*price M C d)

theorem Localized.budget (hp : Localized n P Q) (hn : 1 ≤ n)
    (h : Tube.Box S U R) (hs : SiteBound S M) (hc : 0 ≤ C) (hw : Tube.Box.Bound U R ω C d) :
    ∀ᶠ k in atTop, Budget (U k) (R k) (clip (U k) (position ω) P)
      (clip (U k) (position ω) Q) (charge n M C d) := by
  obtain ⟨J,hj,hq,ha⟩ := hp.cover hn (position ω) (sites ω P)
    (fun _ hi => (mem_sites hp.bounded).mp hi)
  have he := (eventually_all_finset J).mpr fun z hz =>
    (ready_at h hs hw z.1 (hq z hz).1).and (ready_at h hs hw z.1 (mul_pos two_pos (hq z hz).1))
  filter_upwards [he,h.finite] with k hk hl
  have hb := covered hl (sub (U k) (position ω) P) (sub (U k) (position ω) Q)
    (UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle.disjoint _ _ hp.disjoint) hk (fun z hz _ hi => (hq z hz).2 _ ((mem_clip _ _).mp hi).2)
    (fun i hi => ha i ((mem_sites hp.bounded).mpr ((mem_clip _ _).mp hi).2))
  exact ⟨hb.disjoint,fun Z hZ => (hb.bound Z hZ).trans
    (mul_le_mul_of_nonneg_right hj (mul_nonneg (by norm_num) (price_nonneg hc M d)))⟩

theorem Localized.reverse (hp : Localized n Q P) (hn : 1 ≤ n)
    (h : Tube.Box S U R) (hs : SiteBound S M) (hc : 0 ≤ C) (hw : Tube.Box.Bound U R ω C d) :
    ∀ᶠ k in atTop, Budget (U k) (R k) (clip (U k) (position ω) P)
      (clip (U k) (position ω) Q) (charge n M C d) := by
  filter_upwards [hp.budget hn h hs hc hw] with k hk
  exact ⟨hk.disjoint.symm,fun Z hZ => (info_symm ..).trans_le (hk.bound Z hZ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
