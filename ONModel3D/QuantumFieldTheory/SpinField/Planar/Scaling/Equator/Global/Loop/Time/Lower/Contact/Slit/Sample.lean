module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One curved slit width and one sequence of lattice placements control all distant probes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Metric Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (D)
open Arm.Buffer (cap window_cap price)
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ} {t : ℕ → ℝ}
  {r ε : ℝ}

private theorem straight_prior_zero (r a : ℝ) : Arm.Opening.prior r a 0 = Arm.Opening.ends r a := by
  have h : Arm.Slot.keep r 0 = D r := by
    ext z
    simp only [Arm.Slot.keep,Arm.Slot.K,Arm.Slot.L,mem_union,mem_inter_iff,mem_ofPred_eq,zero_mul,neg_zero]
    exact ⟨fun he => he.elim And.left And.left,fun he =>
      (le_total z.re 0).elim (fun hh => Or.inl ⟨he,hh⟩) fun hh => Or.inr ⟨he,hh⟩⟩
  rw [Arm.Opening.prior,h]
  exact inter_eq_self_of_subset_right inter_subset_left

private theorem eventual_price {R : ℕ → ℝ} {η : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (f : Curve) (hR : Tendsto R U atTop) (hn : Narrow f U R) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ᶠ i in U,
      price (Plane.entropy ν) (seam f (R i) e) (keep f (R i) e) (cap (R i) (1/2)) ≤ η := by
  have hα : 0 < (1/64 : ℝ) := by norm_num
  obtain ⟨p₀,C,hp₀,_,hc⟩ :=
    Equator.Contact.local_of (Equator.Contact.shoulder hν hα (by norm_num))
  obtain ⟨p,⟨hp,hp'⟩,hpη⟩ := Equator.Contact.Ends.choose hp₀ hα (by positivity : 0 < η/4) C
  let l : ℝ := 1/2
  have hl : 0 < l := by norm_num [l]
  let s := min (1/65536) (min (l/1024) (p*l))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/65536 := min_le_left ..
  have h₁ : s ≤ l/1024 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : s ≤ p*l := (min_le_right ..).trans (min_le_right ..)
  have ha : 0 < s^2/4 := by positivity
  have ha' : s^2/4 ≤ 1/8 := by nlinarith only [hs,hs']
  have hwidth : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 (min l (s^2/4/8)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨e,he,hgood⟩ := (hwidth.and (hn (s^2/4) ha ha' (η/4) (by positivity))).exists
  refine ⟨e,he.1,(lt_min_iff.mp he.2).1,?_⟩
  filter_upwards [hgood,hR.eventually_gt_atTop (0:ℝ)] with i hi hr
  have hEnds := Equator.Contact.Slit.bound (Plane.box hν).submod hc hr hl le_rfl
    ⟨hp,hp'.trans (min_le_left ..)⟩ hs hs' h₁ h₂ 0
  rw [Arm.Opening.shoulder,straight_prior_zero] at hEnds
  have hprice := price_bound hν f hr ha ha' (lt_min_iff.mp he.2).2.le hi
  linarith only [hprice,hEnds,hpη]

theorem sample_uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (f : Curve) (hr : 0 < r) (hnarrow : Narrow f U (fun i => exp (t i)*r)) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ {X : Set ℂ}, Sweep.Window X → Disjoint X (ball 0 (4*r)) →
        ∀ᶠ p in Light.mesh U, Light.Patch.cost (test t ω X) (test t ω (ball 0 r)) p -
          Light.Patch.cost (test t ω X) (test t ω (keep f r e)) p ≤ ε := by
  let R : ℕ → ℝ := fun i => exp (t i)*r
  have hR : Tendsto R U atTop := by
    simpa only [R,Function.comp_apply,mul_comm r] using (tendsto_exp_atTop.comp ht).const_mul_atTop hr
  obtain ⟨e,he,he',hslit⟩ := eventual_price hν f hR hnarrow (show 0 < ε/4 by positivity)
  choose ω hω hfee using fun i => Light.witness hν
    (window_seam f (R i) e) (window_keep f (R i) e) (window_cap (R i) (1/2))
    (show 0 < ε/4 by positivity) le_rfl
  refine ⟨e,he,he',ω,hω,fun {X} hX hd => ?_⟩
  have hDisk : Disjoint X (ball (0 : ℂ) r) :=
    hd.mono_right (ball_subset_ball (by linarith only [hr]))
  have hKeep : Disjoint X (keep f r e) := hDisk.mono_right ((show keep f r e ⊆ D r from inter_subset_left).trans (Seam.disk r).subset)
  have hFit : Light.Fitted U (test t ω X) (test t ω (keep f r e)) (test t ω (ball 0 r)) := by
    filter_upwards with i
    have hn := exp_pos (t i)
    filter_upwards [Plane.Limit.eventually_layer (test t ω X i 0),
      Plane.Limit.eventually_layer (test t ω (keep f r e) i 0),
      Plane.Limit.eventually_layer (test t ω (ball 0 r) i 0)] with n h₁ h₂ h₃
    exact ⟨sites_disjoint (hX.magnify hn) ((window_keep f r e).magnify hn)
        (Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hKeep) _,
      sites_disjoint (hX.magnify hn) ((window_ball (0:ℂ) r).magnify hn)
        (Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hDisk) _,h₁,h₂,h₃⟩
  rw [show ε = ε/2 + ε/2 by ring]
  refine hFit.approx ?_ (ε/2) (half_pos hε)
  intro δ hδ
  filter_upwards [hslit] with i hi
  let N := exp (t i)
  have hn : 0 < N := exp_pos _
  have hRpos : 0 < R i := mul_pos hn hr
  have hFar : Disjoint (magnify N X) (ball (0 : ℂ) (4*R i)) := by
    rw [show 4*R i = N*(4*r) by dsimp [R,N]; ring,← Seam.magnify_ball_zero hn]
    exact Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hd
  have hFarDisk : Disjoint (magnify N X) (D (R i)) := by
    rw [Seam.disk]
    exact hFar.mono_right (ball_subset_ball (by linarith only [hRpos]))
  have hFarCap := hFar.mono_right (Seam.cap_subset hRpos)
  have hDiskCap : Disjoint (D (R i)) (cap (R i) (1/2)) := disjoint_sdiff_self_right
  let w := ω i
  let A := sites w (magnify N X)
  let K := sites w (keep f (R i) e)
  let S := sites w (seam f (R i) e)
  let C := sites w (cap (R i) (1/2))
  have hS := window_seam f (R i) e
  have hK := window_keep f (R i) e
  have hC := window_cap (R i) (1/2)
  have hUnion : sites w (D (R i)) = K ∪ S := by
    change sites w (D (R i)) = sites w (keep f (R i) e) ∪ sites w (seam f (R i) e)
    rw [← sites_union hK.bounded hS.bounded,keep_seam]
  filter_upwards [hfee i,Plane.Limit.eventually_layer A,Plane.Limit.eventually_layer K,
    Plane.Limit.eventually_layer S,Plane.Limit.eventually_layer C] with n hf hAn hKn hSn hCn
  have hSC : Disjoint S C :=
    sites_disjoint hS hC (hDiskCap.mono_left sdiff_subset) w
  have hKSC : Disjoint K (S ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨sites_disjoint hK hS disjoint_sdiff_self_right w,
      sites_disjoint hK hC (hDiskCap.mono_left inter_subset_left) w⟩
  have hASC : Disjoint A (S ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨sites_disjoint (hX.magnify hn) hS
      (hFarDisk.mono_right sdiff_subset) w,sites_disjoint (hX.magnify hn) hC hFarCap w⟩
  change Light.reading (Plane.record n ∅) A (sites w (magnify N (keep f r e)))
    (sites w (magnify N (ball 0 r))) ≤ _
  rw [keep_scale f hn hr,Seam.magnify_ball_zero hn,← Seam.disk (R i),hUnion]
  apply (Seam.reading_le_fee hAn hKn hSn hCn hSC hKSC hASC).trans
  have hm := add_le_add_right hi (ε/4)
  change Arm.Opening.Finite.fee (Plane.record n ∅) S K C ≤ price (Plane.entropy ν) (seam f (R i) e) (keep f (R i) e) (cap (R i) (1/2)) + ε/4 at hf
  linarith only [hf,hm,hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
