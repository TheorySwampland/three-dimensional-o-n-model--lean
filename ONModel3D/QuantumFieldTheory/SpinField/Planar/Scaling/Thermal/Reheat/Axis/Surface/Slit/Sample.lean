module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single price for a narrow curved slit bounds every far-away
test on the sampled disk in that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Filter MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time

section

open Finset

private theorem reading_le_fee (β : Length.Band) {n : ℕ} {X K S C : Finset Sweep.Site}
    (hX : X ⊆ Equator.Plane.layer n) (hK : K ⊆ Equator.Plane.layer n)
    (hS : S ⊆ Equator.Plane.layer n) (hC : C ⊆ Equator.Plane.layer n)
    (hSC : Disjoint S C) (hKSC : Disjoint K (S ∪ C)) (hXSC : Disjoint X (S ∪ C)) :
    Light.reading (record β n ∅) X K (K ∪ S) ≤
      Equator.Arm.Opening.Finite.fee (record β n ∅) S K C := by
  rw [Room.price_read β n hS hC hSC]
  let E := Equator.Plane.layer n \ (S ∪ C)
  let F := record β n ∅
  have hKE : K ⊆ E := subset_sdiff.mpr ⟨hK,hKSC⟩
  have hXE : X ⊆ E := subset_sdiff.mpr ⟨hX,hXSC⟩
  have hSE : Disjoint S E := disjoint_sdiff_self_right.mono_left subset_union_left
  have hmono : cmi F S K X ≤ cmi F S K E :=
    ((record_law β n).submodular ∅ (empty_subset _)).cmi_mono (Subset.refl _) hXE hSE
  calc
    Light.reading F X K (K ∪ S) = cmi F X K S := by
      simp only [Light.reading,cmi,union_assoc]
      ring
    _ = cmi F S K X := cmi_symm F X K S
    _ ≤ cmi F S K E := hmono
    _ = Light.reading F S K E := by
      simp only [Light.reading,cmi,union_assoc,union_eq_right.mpr hKE]
      ring

end

open Set Metric Real
open Equator.Arm.Slot (D)
open Equator.Arm.Buffer (cap window_cap price)
open Lower.Contact (test)
open Lower.Slit (Curve seam keep window_seam window_keep keep_seam keep_scale)

def Fees (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop :=
  ∀ (f : Curve) (r : ℝ), 0 < r → ∀ ε : ℝ, 0 < ε → ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∀ᶠ i in U,
    let R := exp (t i)*r
    price (entropy (b i)) (seam f R e) (keep f R e) (cap R (1/2)) ≤ ε

variable {b : ℕ → Length.Band} {U : Ultrafilter ℕ} {t : ℕ → ℝ} {r ε : ℝ}

theorem sample_uniform (hq : Fees b t U)
    (f : Curve) (hr : 0 < r) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e < 1/2 ∧ ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ {X : Set ℂ}, Sweep.Window X → Disjoint X (ball 0 (4*r)) →
        ∀ᶠ p in Light.mesh U, Patch.cost b (test t ω X) (test t ω (ball 0 r)) p -
          Patch.cost b (test t ω X) (test t ω (keep f r e)) p ≤ ε := by
  let R : ℕ → ℝ := fun i => exp (t i)*r
  obtain ⟨e,he,he',hslit⟩ := hq f r hr _ (show 0 < ε/4 by positivity)
  choose ω hω hfee using fun i => Room.witness (b i)
    (window_seam f (R i) e) (window_keep f (R i) e) (window_cap (R i) (1/2))
    (show 0 < ε/4 by positivity) le_rfl
  refine ⟨e,he,he',ω,hω,fun {X} hX hd => ?_⟩
  have hDisk : Disjoint X (ball (0 : ℂ) r) :=
    hd.mono_right (ball_subset_ball (by linarith only [hr]))
  have hKeep : Disjoint X (keep f r e) := hDisk.mono_right ((show keep f r e ⊆ D r from inter_subset_left).trans (Lower.Seam.disk r).subset)
  have hFit : Light.Fitted U (test t ω X) (test t ω (keep f r e)) (test t ω (ball 0 r)) := by
    filter_upwards with i
    have hn := exp_pos (t i)
    filter_upwards [Equator.Plane.Limit.eventually_layer (test t ω X i 0),
      Equator.Plane.Limit.eventually_layer (test t ω (keep f r e) i 0),
      Equator.Plane.Limit.eventually_layer (test t ω (ball 0 r) i 0)] with n h₁ h₂ h₃
    exact ⟨sites_disjoint (hX.magnify hn) ((window_keep f r e).magnify hn)
        (Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hKeep) _,
      sites_disjoint (hX.magnify hn) ((window_ball (0:ℂ) r).magnify hn)
        (Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hDisk) _,h₁,h₂,h₃⟩
  rw [show ε = ε/2 + ε/2 by ring]
  refine Patch.approx b hFit ?_ (ε/2) (half_pos hε)
  intro δ hδ
  filter_upwards [hslit] with i hi
  let N := exp (t i)
  have hn : 0 < N := exp_pos _
  have hRpos : 0 < R i := mul_pos hn hr
  have hFar : Disjoint (magnify N X) (ball (0 : ℂ) (4*R i)) := by
    rw [show 4*R i = N*(4*r) by dsimp [R,N]; ring,← Lower.Seam.magnify_ball_zero hn]
    exact Set.disjoint_image_of_injective (smul_right_injective ℂ hn.ne') hd
  have hFarDisk : Disjoint (magnify N X) (D (R i)) := by
    rw [Lower.Seam.disk]
    exact hFar.mono_right (ball_subset_ball (by linarith only [hRpos]))
  have hFarCap := hFar.mono_right (Lower.Seam.cap_subset hRpos)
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
  filter_upwards [hfee i,Equator.Plane.Limit.eventually_layer A,Equator.Plane.Limit.eventually_layer K,
    Equator.Plane.Limit.eventually_layer S,Equator.Plane.Limit.eventually_layer C] with n hf hAn hKn hSn hCn
  have hSC : Disjoint S C :=
    sites_disjoint hS hC (hDiskCap.mono_left sdiff_subset) w
  have hKSC : Disjoint K (S ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨sites_disjoint hK hS disjoint_sdiff_self_right w,
      sites_disjoint hK hC (hDiskCap.mono_left inter_subset_left) w⟩
  have hASC : Disjoint A (S ∪ C) :=
    Finset.disjoint_union_right.mpr ⟨sites_disjoint (hX.magnify hn) hS
      (hFarDisk.mono_right sdiff_subset) w,sites_disjoint (hX.magnify hn) hC hFarCap w⟩
  change Light.reading (record (b i) n ∅) A (sites w (magnify N (keep f r e)))
    (sites w (magnify N (ball 0 r))) ≤ _
  rw [keep_scale f hn hr,Lower.Seam.magnify_ball_zero hn,← Lower.Seam.disk (R i),hUnion]
  apply (reading_le_fee (b i) hAn hKn hSn hCn hSC hKSC hASC).trans
  have hm := add_le_add_right hi (ε/4)
  change Equator.Arm.Opening.Finite.fee (record (b i) n ∅) S K C ≤ price (entropy (b i)) (seam f (R i) e) (keep f (R i) e) (cap (R i) (1/2)) + ε/4 at hf
  linarith only [hf,hm,hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
