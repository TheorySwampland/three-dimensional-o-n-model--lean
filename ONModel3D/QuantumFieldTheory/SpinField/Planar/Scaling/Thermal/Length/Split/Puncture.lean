module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Witness

/-! The marked exchange survives deletion of any small set of
ordinary ends. Apply it after deleting the same translated set in
each of the three boxes, retaining half the available volume. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics.PhaseDiagram NonGaussian NearLeg
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H far Apart)
open Return (Active)
open Ratio.Mark

variable {C c D : ℝ} {r : ℕ}

def Outside (r : ℕ) (F : Finset Site) (w : Site) : Prop :=
  w ∈ box (8*r) ∧ (r:ℝ) ≤ ‖w‖ ∧ w ∉ F

private theorem translate {F : Finset Site} {w : Site}
    (hw : w ∈ box (5*r/2)) (hn : w ∉ F.image (fun z => z + far r)) :
    Outside r F (w - far r) := by
  obtain ⟨h₁,h₂⟩ := outside hw
  refine ⟨?_,?_,fun he => hn (Finset.mem_image.mpr ⟨_,he,sub_add_cancel ..⟩)⟩
  · rw [Critical.mem_box_norm,← dist_eq_norm,dist_comm,dist_eq_norm]
    exact Critical.mem_box_norm.mp h₂
  · rwa [← dist_eq_norm,dist_comm]

theorem puncture (hC : 1 ≤ C) (hc : 0 < c) (hd : Density D c) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∃ N : ℕ, ∀ (β : Band) (j : ℕ),
      N ≤ j → (2:ℝ)^j * m β ≤ D →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (B ν) (-slope) C (2^j) →
      ∀ F : Finset Site, (F.card:ℝ) < δ * (↑(2^j:ℕ):ℝ)^3 →
      ∃ u v : Site, Outside (2^j) F u ∧ Outside (2^j) F v ∧
        a * (A ν (2^j) * B ν (2^j)) ≤ H ν 0 u v := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨δ,b,K,hδ,hb,hK,d,hp⟩ := patch_all hC hc hd
  obtain ⟨t,P,hP,ht⟩ := charges hC' hδ
  obtain ⟨e,he,hl⟩ := first_floor hC'
  obtain ⟨a,ha,hf⟩ := force (half_pos hδ) hb hK hP he
  refine ⟨δ/2,a,half_pos hδ,ha,max t d,?_⟩
  intro β j hj hw ν hr F hF
  have hν := Active.band β
  have hR : 0 < (2:ℕ)^j := by positivity
  obtain ⟨U,V,Y,hU,hV,hvol,he⟩ := hp β j ((le_max_right ..).trans hj) hw hr
  let x := far (2^j)
  let T := F.image (fun z => z + x)
  have hT : (T.card:ℝ) < δ/2 * (↑(2^j:ℕ):ℝ)^3 :=
    lt_of_le_of_lt (Nat.cast_le.mpr Finset.card_image_le) hF
  have h₀ : (T.card:ℝ) < δ * (↑(2^j:ℕ):ℝ)^3 :=
    hT.trans_le (mul_le_mul_of_nonneg_right (half_le_self hδ.le) (by positivity))
  obtain ⟨u,hu⟩ := Finset.sdiff_nonempty_of_card_lt_card (Nat.cast_lt.mp (h₀.trans_le hU))
  obtain ⟨v,hv⟩ := Finset.sdiff_nonempty_of_card_lt_card (Nat.cast_lt.mp (h₀.trans_le hV))
  obtain ⟨hu,hu'⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hy,hbg⟩ := he u hu v hv
  have ha' : Apart (2^j) δ u v (Y \ T) :=
    ⟨hy.left,hy.right,Finset.sdiff_subset.trans hy.near,hy.gap,
      fun z hz => hy.gapLeft z (Finset.sdiff_subset hz),
      fun z hz => hy.gapRight z (Finset.sdiff_subset hz)⟩
  have hy' : δ/2 * (↑(2^j:ℕ):ℝ)^3 ≤ ((Y \ T).card : ℝ) := by
    have h : (Y.card:ℝ) ≤ ((Y \ T).card:ℝ) + T.card := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    linarith only [h,hT,hvol]
  have near (y : Site) (h : y ∈ Y \ T) : y ∈ box (5*2^j/2) :=
    Critical.Cut.box_subset (show 2^j ≤ 5*2^j/2 by omega) (ha'.near h)
  have hx (y : Site) (h : y ∈ Y \ T) : (↑(2^j:ℕ):ℝ) ≤ dist x y := (outside (near y h)).1
  have hg := ht β j ((le_max_left ..).trans hj) hr x u v _ ha'
    (outside hy.left).1 (outside hy.right).1
  have hs := hf β _ x u v _ _ _ hR (hν.A_pos hR) (hν.amplitude_pos _) ha'.near
    hy' (hl β j hr) hx hg (fun z hz => hbg z (Finset.sdiff_subset hz))
  rcases hs with h|⟨y,hy'',h⟩
  · refine ⟨u-x,v-x,translate hy.left hu',translate hy.right hv',?_⟩
    rw [H,Return.Label.center hν] at h
    exact h
  · refine ⟨y-x,u-x,translate (near _ hy'') (Finset.mem_sdiff.mp hy'').2,translate hy.left hu',?_⟩
    rw [H,Return.Label.center hν] at h
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
