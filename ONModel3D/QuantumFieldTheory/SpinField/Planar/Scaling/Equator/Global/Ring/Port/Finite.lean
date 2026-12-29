module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Region.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Measured

/-! The three separation bounds use the same volume and the same
record of all the straight ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt

open Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Rim Arm.Opening

variable {ι : Type} [Fintype ι] {q s R c : ℝ} {A C T : Set ℂ}
    (b : Belt ι q s R A C T)

theorem finite (hs : 0 < s) (hq : 0 < q) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (ω : Circle × ℂ)
    (h : ∀ X : Finset Sweep.Site, ∀ᶠ n in atTop, Region.Bound q s R c b.o ω X n) :
    ∀ᶠ n in atTop, cmi (Plane.record n ∅) (sites ω A) (sites ω C) (remote ω T n) ≤
      3*(c*(R/s)^2) + ∑ i, Finite.fee (Plane.record n ∅)
        (sites ω ((b.port i).lip q)) (sites ω ((b.port i).high q)) (sites ω (b.port i).low) := by
  have hw := b.w_le ω hc
  have hy := b.record_subset ω
  have hy' := hy.trans Finset.sdiff_subset
  have hac := sites_disjoint ha hc b.hAC ω
  filter_upwards [Plane.Limit.eventually_layer (sites ω A),Plane.Limit.eventually_layer (sites ω C),
    h (sites ω A ∪ sites ω b.K),h (sites ω b.W),b.cap ω hs hu ha hc] with n hnA hnC hwide hn hcap
  have ht := remote_le ω T n
  have htc := b.off_c ω hc n
  have hown := hy'.trans hnC
  refine Ring.Cut.bound (Plane.record_law n) hnA ht hnC (b.off_a ω ha n) hac htc
    hw (b.k_le ω hc) (K₂ := (sites ω C \ sites ω b.W) \ sites ω b.K) rfl
    (b.tip_subset ω) (b.tip_disjoint ω hs hu) (b.core_subset ω) ?_ ?_ ?_ hcap
  · exact hwide _ _ _ (Finset.Subset.refl _)
      (Finset.union_subset ht (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hnC)))
      (Finset.empty_subset _) (by simp) (by simp) (b.bound_ak ω ha hc) (b.distance ω ha hc n)
  · exact hn _ _ _ Finset.sdiff_subset Finset.sdiff_subset hown
      ((disjoint_sdiff_self_right.mono_left Finset.sdiff_subset).mono_right hy)
      (disjoint_sdiff_self_left.mono_right
        (hy'.trans Finset.subset_union_right))
      (fun _ hi => b.bound_w ω hc _ (Finset.mem_sdiff.mp hi).1) (b.away ω hc n)
  · exact hn _ _ _ (b.core_subset ω)
      (Finset.union_subset (Finset.union_subset hnA ht)
        (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hnC))) hown
      ((disjoint_sdiff_self_right.mono_left (b.core_subset ω)).mono_right hy)
      (Finset.disjoint_union_left.mpr ⟨(Finset.disjoint_union_left.mpr
        ⟨hac.mono_right hy',htc.mono_right hy'⟩),disjoint_sdiff_self_left⟩)
      (fun _ hi => b.bound_w ω hc _ (b.core_subset ω hi)) (b.outside ω hs hq hu ha hc n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt
end
