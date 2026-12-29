module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The slit price selects one lattice placement at each scale.
That placement controls the information loss for every exterior probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam

open Set Metric Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Arm.Buffer (cap window_cap middle)
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ} {t : ℕ → ℝ}
  {r ε : ℝ}

theorem sample_uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ {X : Set ℂ}, Sweep.Window X → Disjoint X (ball 0 (4*r)) →
        ∀ᶠ p in Light.mesh U, Light.Patch.cost (test t ω X) (test t ω (ball 0 r)) p -
          Light.Patch.cost (test t ω X) (test t ω (keep r e)) p ≤ ε := by
  obtain ⟨e,he,he',hslit⟩ := QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.slit
    hν (1/2) (by norm_num) le_rfl (ε/4) (by positivity)
  let R : ℕ → ℝ := fun i => exp (t i)*r
  have hR : Tendsto R U atTop := by
    simpa only [R,Function.comp_apply,mul_comm r] using (tendsto_exp_atTop.comp ht).const_mul_atTop hr
  choose ω hω hfee using fun i => Light.witness hν
    (window_seam (R i) e) (window_keep (R i) e) (window_cap (R i) (1/2))
    (show 0 < ε/4 by positivity) le_rfl
  refine ⟨e,he,he',ω,hω,fun {X} hX hd => ?_⟩
  have hDisk : Disjoint X (ball (0 : ℂ) r) :=
    hd.mono_right (ball_subset_ball (by linarith only [hr]))
  have hKeep : Disjoint X (keep r e) := hDisk.mono_right ((keep_subset r e).trans (disk r).subset)
  have hFit : Light.Fitted U (test t ω X) (test t ω (keep r e)) (test t ω (ball 0 r)) := by
    filter_upwards with i
    have hn := exp_pos (t i)
    filter_upwards [Plane.Limit.eventually_layer (test t ω X i 0),
      Plane.Limit.eventually_layer (test t ω (keep r e) i 0),
      Plane.Limit.eventually_layer (test t ω (ball 0 r) i 0)] with n h₁ h₂ h₃
    exact ⟨sites_disjoint (hX.magnify hn) ((window_keep r e).magnify hn)
        (Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hKeep) _,
      sites_disjoint (hX.magnify hn) ((window_ball (0:ℂ) r).magnify hn)
        (Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hDisk) _,h₁,h₂,h₃⟩
  rw [show ε = ε/2 + ε/2 by ring]
  refine hFit.approx ?_ (ε/2) (half_pos hε)
  intro δ hδ
  filter_upwards [hR.eventually hslit] with i hi
  let N := exp (t i)
  have hn : 0 < N := exp_pos _
  have hRpos : 0 < R i := mul_pos hn hr
  have hFar : Disjoint (magnify N X) (ball (0 : ℂ) (4*R i)) := by
    rw [show 4*R i = N*(4*r) by dsimp [R,N]; ring,← magnify_ball_zero hn]
    exact Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hd
  have hFarDisk : Disjoint (magnify N X) (D (R i)) := by
    rw [disk]
    exact hFar.mono_right (ball_subset_ball (by linarith only [hRpos]))
  have hFarCap := hFar.mono_right (cap_subset hRpos)
  have hDiskCap : Disjoint (D (R i)) (cap (R i) (1/2)) := disjoint_sdiff_self_right
  let w := ω i
  let A := sites w (magnify N X)
  let K := sites w (keep (R i) e)
  let S := sites w (seam (R i) e)
  let C := sites w (cap (R i) (1/2))
  have hS := window_seam (R i) e
  have hK := window_keep (R i) e
  have hC := window_cap (R i) (1/2)
  have hUnion : sites w (D (R i)) = K ∪ S := by
    change sites w (D (R i)) = sites w (keep (R i) e) ∪ sites w (seam (R i) e)
    rw [← sites_union hK.bounded hS.bounded,keep_seam]
  filter_upwards [hfee i,Plane.Limit.eventually_layer A,Plane.Limit.eventually_layer K,
    Plane.Limit.eventually_layer S,Plane.Limit.eventually_layer C] with n hf hAn hKn hSn hCn
  have hSC : Disjoint S C :=
    sites_disjoint hS hC (hDiskCap.mono_left sdiff_subset) w
  have hKSC : Disjoint K (S ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨sites_disjoint hK hS disjoint_sdiff_self_right w,
      sites_disjoint hK hC (hDiskCap.mono_left (keep_subset ..)) w⟩
  have hASC : Disjoint A (S ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨sites_disjoint (hX.magnify hn) hS
      (hFarDisk.mono_right sdiff_subset) w,sites_disjoint (hX.magnify hn) hC hFarCap w⟩
  change Light.reading (Plane.record n ∅) A (sites w (magnify N (keep r e)))
    (sites w (magnify N (ball 0 r))) ≤ _
  rw [keep_scale hn,magnify_ball_zero hn,← disk (R i),hUnion]
  apply (reading_le_fee hAn hKn hSn hCn hSC hKSC hASC).trans
  have hm := add_le_add_right hi (ε/4)
  change Arm.Opening.Finite.fee (Plane.record n ∅) S K C ≤ middle (Plane.entropy ν) (R i) (1/2) e + ε/4 at hf
  linarith only [hf,hm,hδ]

theorem sample (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hr : 0 < r) (hε : 0 < ε) {X : Set ℂ} (hx : Sweep.Window X)
    (hd : Disjoint X (ball 0 (4*r))) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ᶠ p in Light.mesh U, Light.Patch.cost (test t ω X) (test t ω (ball 0 r)) p -
        Light.Patch.cost (test t ω X) (test t ω (keep r e)) p ≤ ε := by
  obtain ⟨e,he,he',ω,hω,h⟩ := sample_uniform hν ht hr hε
  exact ⟨e,he,he',ω,hω,h hx hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam
end
