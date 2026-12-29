module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Tip
import Mathlib.Tactic.Linarith

/-! The recentered pressure converges to the same sharp end profile
for every comparison angle. From inside we exhaust the sharp sector.
From outside we tilt its edge through the root and add a vanishing patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M K b t r p A : ℝ}

private theorem upper (hs : StripEntropy S M) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (ht : t ∈ Icc (1/10:ℝ) (1/5)) (hr : 0 < r) (p : ℝ) :
    Tendsto (fun N => inside S (view b N t r p ∩ wedge b p 0) 0) atTop (𝓝 (Lo S b p)) := by
  have ha : b ∈ Ioo 0 (π/2) := ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩
  have he := wedge_read S ha (show (0:ℝ) ∈ Ico 0 b from ⟨le_rfl,hb.1⟩) p
  rw [sub_zero,projected_self S ha] at he
  rw [← he]
  apply tendsto_inside hs.submod hs.site
    (fun N => (measurable_view b N t r p).inter (measurable_wedge _ _ _))
    (Eventually.of_forall fun _ => inter_subset_right)
  exact fun z hz => (exhaust hb ht hr p z hz).mono fun _ h => ⟨h,hz⟩

private theorem lower (hs : StripEntropy S M) (hb : b ∈ Ioo 0 (π/2)) (hp : 0 < p)
    (hl : Tendsto (fun n => projected S b (b - tilt b n) p) atTop (𝓝 (Lo S b p))) :
    Tendsto (fun n => inside S (wedge b p (tilt b n) ∪ patch p (tilt b n)) 0)
      atTop (𝓝 (Lo S b p)) := by
  have hw : Tendsto (fun n => inside S (wedge b p (tilt b n)) 0) atTop (𝓝 (Lo S b p)) := by
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    exact (wedge_read S hb ⟨(tilt_mem hb.1 n).1.le,sub_pos.mp (sub_tilt_mem hb n).1⟩ p).symm
  have h := patch_limit hs hp (tilt_zero b) (D := fun n => wedge b p (tilt b n))
    (fun _ => measurable_wedge ..)
  simpa only [sub_add_cancel,zero_add] using h.add hw

theorem terminal (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5)) :
    ∀ᵐ p ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun N => Pose.H S b r N t (N-p)) atTop (𝓝 (Lo S b p)) := by
  have ha : b ∈ Ioo 0 (π/2) := ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩
  filter_upwards [projected_limit hs hf he hK hh ha,ae_restrict_mem measurableSet_Ioi]
    with p hl hp
  have hv : Tendsto (fun N => inside S (view b N t r p) 0) atTop (𝓝 (Lo S b p)) := by
    apply tendsto_order.mpr
    constructor
    · intro a h
      obtain ⟨n,hn⟩ := ((lower hs ha hp hl).eventually (lt_mem_nhds h)).exists
      filter_upwards [enclosure hb ht hr p (tilt_mem hb.1 n)] with N hN
      exact hn.trans_le (inside_antitone hs.submod hs.site (measurable_view ..)
        ((measurable_wedge ..).union (measurable_patch ..)) hN _)
    intro a h
    filter_upwards [(upper hs hb ht hr p).eventually (gt_mem_nhds h)] with N hN
    have hm := measurable_view b N t r p
    exact lt_of_le_of_lt (inside_antitone hs.submod hs.site
      (hm.inter (measurable_wedge ..)) hm inter_subset_left _) hN
  refine hv.congr' ?_
  filter_upwards [eventually_ge_atTop (r / sin b)] with N hN
  rw [Pose.read_eq S hb ⟨by linarith only [hb.2,ht.1],ht.2⟩ hr
    ((div_le_iff₀ (acute_sine ha)).mp hN),view_read hf]

theorem data (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hA : 0 < A)
    (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5)) :
    Shift.Data S A (fun N l => Pose.H S b (b*A) N t l) (Lo S b) where
  hm := measurable_H S b (b*A) t
  em := measurable_Lo S b
  bound := fun _ _ hN hv => small hs he hA hb ht hN hv
  limit := terminal hs hf he hK hh (mul_pos hb.1 hA) hb ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end
