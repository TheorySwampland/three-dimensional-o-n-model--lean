module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Buffer
import UniqueCFT.Entropy.Strip.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of extending the two straight buffers

The lower rectangle has height 4R. Above the test the central
rectangle has height 4R-e. The extra length is H-4R on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge charge_eq)

variable {S : Finset Sweep.Site → ℝ} {b R e H W : ℝ}

private def shelf (W a d : ℝ) := {z : ℂ | |z.re| < W ∧ a < z.im ∧ z.im < d}

private theorem shelf_window (W a d : ℝ) : Sweep.Window (shelf W a d) := by
  refine ⟨((isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))).measurableSet,
    (window_room W (max (-a) d)).bounded.subset ?_⟩
  rintro z ⟨hx,ha,hd⟩
  exact ⟨hx,abs_lt.mpr ⟨by linarith only [ha,le_max_left (-a) d],hd.trans_le (le_max_right ..)⟩⟩

private theorem shelf_cost (ht : TranslationInvariant S) (W a d : ℝ) :
    average S (shelf W a d) = stripCost S (2*W) (d-a) := by
  rw [Jump.Depth.transpose ht,← average_band ht]
  apply average_translate ht (window_band ..) (shelf_window ..) (Complex.mk W 0)
  intro z
  simp only [shelf,mem_ofPred_eq,abs_lt,mem_band,Complex.add_im,Complex.add_re,zero_add]
  constructor
  · rintro ⟨⟨hx,hy⟩,hu,hv⟩
    exact ⟨hu,hv,by linarith only [hx],by linarith only [hy]⟩
  rintro ⟨hu,hv,hx,hy⟩
  exact ⟨⟨by linarith only [hx],by linarith only [hy]⟩,hu,hv⟩

private theorem bar_cost (hs : StripEntropy S b) (W H : ℝ) :
    average S (bar W H) = stripCost S (2*W) H := by
  rw [← sub_zero H,← shelf_cost hs.translate]
  simp only [sub_zero]
  refine (average_eq_of_inclusion_area hs.site (shelf_window ..) (window_bar ..)
    (fun _ h => ⟨h.1,h.2.1.le,h.2.2⟩) ?_).symm
  have h₁ : shelf W 0 H =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (-W) W ×ˢ Ioo 0 H) := by
    ext z
    exact and_congr abs_lt Iff.rfl
  have h₂ : bar W H =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (-W) W ×ˢ Ico 0 H) := by
    ext z
    exact and_congr abs_lt Iff.rfl
  rw [h₁,h₂,measureReal_def,measureReal_def,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change ((volume.prod volume) (Ioo (-W) W ×ˢ Ioo 0 H)).toReal =
    ((volume.prod volume) (Ioo (-W) W ×ˢ Ico 0 H)).toReal
  rw [Measure.prod_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,Real.volume_Ico]

private theorem reduce_cost {X B D Y A K : Set ℂ} (hs : Submodular S)
    (hx : Sweep.Window X) (hb : Sweep.Window B) (hy : Sweep.Window Y)
    (ha : Sweep.Window A) (hk : Sweep.Window K)
    (h₁ : K ⊆ B) (h₂ : X ∪ B ⊆ A) (hd : Disjoint A Y) (he : B ∪ Y = D) :
    average S (X ∪ B) - average S B - (average S (X ∪ D) - average S D) ≤
      average S A + average S (K ∪ Y) - average S K - average S (A ∪ Y) := by
  have h := Jump.Depth.compare hs hx hb hk hy ha h₁ h₂ hd
  rw [charge_eq S hx hb hy,charge_eq S ha hk hy,union_eq_left.mpr (h₁.trans
    (subset_union_right.trans h₂)),union_assoc,he] at h
  linarith only [h]

private theorem lower_loss (hs : StripEntropy S b) (hr : 0 < R)
    (hp : 0 < e) (hH : 4*R ≤ H) (hw : W = 6*R/5) :
    average S (bar R e ∪ bottom W (4*R)) - average S (bottom W (4*R)) -
      (average S (bar R e ∪ bottom W H) - average S (bottom W H)) ≤
      (e/R) * excess S W (8*W) := by
  let Y := bottom W H \ bottom W (4*R)
  have wy : Sweep.Window Y := (window_bottom ..).sdiff (window_bottom ..)
  have h₁ : shelf W (-(4*R)) 0 ∪ Y = shelf W (-H) 0 := by
    ext z
    simp only [shelf,Y,bottom,room,mem_ofPred_eq,mem_union,mem_sdiff,mem_inter_iff,abs_lt]
    grind
  have h₂ : shelf W (-(4*R)) e ∪ Y = shelf W (-H) e := by
    ext z
    simp only [shelf,Y,bottom,room,mem_ofPred_eq,mem_union,mem_sdiff,mem_inter_iff,abs_lt]
    grind
  refine (reduce_cost hs.submod (window_bar ..) (window_bottom ..) wy
    (shelf_window W (-(4*R)) e) (shelf_window W (-(4*R)) 0) ?_ ?_ ?_ ?_).trans ?_
  · rintro z ⟨hx,hy,hz⟩
    exact ⟨⟨hx,abs_lt.mpr ⟨hy,by linarith only [hr,hz]⟩⟩,hz⟩
  · intro z hz
    simp only [shelf,bottom,bar,room,mem_ofPred_eq,mem_union,mem_inter_iff,abs_lt] at hz ⊢
    grind
  · exact disjoint_left.mpr fun z ha hy =>
      hy.2 ⟨⟨ha.1,abs_lt.mpr ⟨ha.2.1,by linarith only [hr,show z.im < 0 from hy.1.2]⟩⟩,hy.1.2⟩
  · unfold Y
    have hi : bottom W (4*R) ⊆ bottom W H := fun _ h => ⟨⟨h.1.1,h.1.2.trans_le hH⟩,h.2⟩
    grind
  rw [h₁,h₂]
  simp only [shelf_cost hs.translate]
  have h := Jump.Depth.wing hs hr (show 0 < W by rw [hw]; positivity)
    (l := 4*R) (u := e) (v := H-4*R)
    (by linarith only [hw,hr]) (by linarith only [hw,hr]) hp (sub_nonneg.mpr hH)
  rw [Inner.Polygon.stripWing] at h
  rw [show 4*R+e = e - -(4*R) by ring,show 4*R+(H-4*R) = 0 - -H by ring,
    show e - -(4*R)+(H-4*R) = e - -H by ring] at h
  rw [show 0 - -(4*R) = 4*R by ring]
  exact h

private theorem upper_loss (hs : StripEntropy S b) (hr : 0 < R)
    (hp : 0 < e) (ht : e ≤ R/1000) (hH : 4*R ≤ H) (hw : W = 6*R/5) :
    average S (bar R e ∪ (top W (4*R) \ bar R e)) - average S (top W (4*R) \ bar R e) -
      (average S (bar R e ∪ (top W H \ bar R e)) - average S (top W H \ bar R e)) ≤
      (e/R) * excess S W (8*W) := by
  let Y := bar W H \ bar W (4*R)
  have wy : Sweep.Window Y := (window_bar ..).sdiff (window_bar ..)
  have h₁ : shelf W e (4*R) ∪ Y = shelf W e H := by
    ext z
    simp only [shelf,Y,bar,mem_ofPred_eq,mem_union,mem_sdiff]
    grind
  have h₂ : bar W (4*R) ∪ Y = bar W H := by
    unfold Y
    have hi : bar W (4*R) ⊆ bar W H := fun _ h => ⟨h.1,h.2.1,h.2.2.trans_le hH⟩
    grind
  refine (reduce_cost hs.submod (window_bar ..) ((window_top ..).sdiff (window_bar ..)) wy
    (window_bar W (4*R)) (shelf_window W e (4*R)) ?_ ?_ ?_ ?_).trans ?_
  · rintro z ⟨hx,hy,hz⟩
    exact ⟨⟨⟨hx,by rwa [abs_of_pos (hp.trans hy)]⟩,(hp.trans hy).le⟩,fun h => hy.not_gt h.2.2⟩
  · intro z hz
    simp only [top,bar,room,mem_ofPred_eq,mem_union,mem_sdiff,mem_inter_iff,abs_lt] at hz ⊢
    grind
  · exact disjoint_left.mpr fun _ ha hy => hy.2 ha
  · ext z
    simp only [Y,top,bar,room,mem_ofPred_eq,mem_union,mem_sdiff,mem_inter_iff,abs_lt]
    grind
  rw [h₁,h₂]
  simp only [shelf_cost hs.translate,bar_cost hs]
  have h := Jump.Depth.wing hs hr (show 0 < W by rw [hw]; positivity)
    (l := 4*R-e) (u := e) (v := H-4*R)
    (by linarith only [hw,hr,ht]) (by linarith only [hw,hr,hp]) hp (sub_nonneg.mpr hH)
  rw [Inner.Polygon.stripWing] at h
  rw [show 4*R-e+e = 4*R by ring,show 4*R-e+(H-4*R) = H-e by ring,
    show 4*R+(H-4*R) = H by ring] at h
  exact h

theorem depth (hs : StripEntropy S b) (hr : 0 < R) (hp : 0 < e)
    (ht : e ≤ R/1000) (hH : 4*R ≤ H) :
    one S (6*R/5) (4*R) R e - one S (6*R/5) H R e ≤
      2 * (e/R) * excess S (6*R/5) (8*(6*R/5)) := by
  rw [one,one,Buffer.price,Buffer.price,add_sub_add_comm,two_mul,add_mul]
  exact add_le_add (lower_loss hs hr hp hH rfl) (upper_loss hs hr hp ht hH rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
