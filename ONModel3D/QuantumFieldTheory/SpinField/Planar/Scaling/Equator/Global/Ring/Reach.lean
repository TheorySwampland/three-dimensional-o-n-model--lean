module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Reach.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Rectangle.Strip
import UniqueCFT.Entropy.Strip.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The price of extending one end of a rectangle

Place the two end tests on opposite sides of the middle rectangle.
The finite conditional information is a difference of two increments
with the same added length. The second increment tends to the rate
times that length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Reach

open Set Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot (charge charge_nonneg charge_eq)
open Arm.Slot.Step.Jump.Flat.Pairing (increment)

variable {S : Finset Sweep.Site → ℝ} {b w l h B : ℝ}

theorem join {a c d : ℝ} (ha : a ≤ c) (hc : c ≤ d) (w : ℝ) :
    block w a c ∪ block w c d = block w a d := by
  ext z
  simp only [block,mem_union,mem_ofPred_eq]
  grind

theorem average_block (hs : StripEntropy S b) (w a d : ℝ) :
    average S (block w a d) = stripCost S w (d-a) := by
  refine (average_eq_of_inclusion_area hs.site (window_strip (w/2) a d) (window_block w a d)
    (fun _ h => ⟨h.2.1.le,h.2.2,h.1⟩) ?_).symm.trans ?_
  swap
  · unfold stripCost
    apply average_translate hs.translate (window_strip ..) (window_strip ..) (Complex.mk (-a) 0)
    intro z
    simp only [mem_strip,Complex.add_im,Complex.add_re,zero_add]
    exact and_congr_right fun _ =>
      and_congr (by constructor <;> intro h <;> linarith only [h])
        (by constructor <;> intro h <;> linarith only [h])
  have hu : strip (w/2) a d =
      Complex.measurableEquivRealProd ⁻¹' (Ioo a d ×ˢ Ioo (-(w/2)) (w/2)) := by
    ext z
    exact ⟨fun h => ⟨h.2,abs_lt.mp h.1⟩,fun h => ⟨abs_lt.mpr h.2,h.1⟩⟩
  have hv : block w a d =
      Complex.measurableEquivRealProd ⁻¹' (Ico a d ×ˢ Ioo (-(w/2)) (w/2)) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,abs_lt.mp h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2,abs_lt.mpr h.2⟩⟩
  rw [hu,hv,measureReal_def,measureReal_def,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change ((volume.prod volume) (Ioo a d ×ˢ Ioo (-(w/2)) (w/2))).toReal =
    ((volume.prod volume) (Ico a d ×ˢ Ioo (-(w/2)) (w/2))).toReal
  rw [Measure.prod_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,Real.volume_Ico]

theorem exact_cost (hs : StripEntropy S b) (hl : 0 < l) (hh : 0 < h) {T : ℝ} (ht : 0 < T) :
    charge S (block w 0 h) (block w (-l) 0) (block w (-l-T) (-l)) =
      stripCost S w (l+h) - stripCost S w l -
        (stripCost S w (T+l+h) - stripCost S w (T+l)) := by
  have hu : -l-T ≤ -l := sub_le_self _ ht.le
  rw [charge_eq S (window_block ..) (window_block ..) (window_block ..),
    union_comm (block w 0 h),join (neg_nonpos.mpr hl.le) hh.le,
    union_comm (block w (-l) 0),join hu (neg_nonpos.mpr hl.le),
    union_comm (block w (-l) h),join hu ((neg_nonpos.mpr hl.le).trans hh.le)]
  simp only [average_block hs,show 0 - -l = l by ring,show h - -l = l+h by ring,
    show 0 - (-l-T) = T+l by ring,show h - (-l-T) = T+l+h by ring]
  ring

theorem limit (hs : StripEntropy S b) (hw : 0 < w) (hl : 0 < l) (hh : 0 < h) :
    Tendsto (fun T : ℝ => charge S (block w 0 h) (block w (-l) 0) (block w (-l-T) (-l)))
      atTop (𝓝 (stripCost S w (l+h) - stripCost S w l - h*stripRate S w)) := by
  have ht : Tendsto (fun T : ℝ => T+l) atTop atTop :=
    tendsto_atTop_add_const_right atTop l tendsto_id
  refine (tendsto_const_nhds.sub ((increment hs hw hh).comp ht)).congr' ?_
  exact (eventually_gt_atTop (0:ℝ)).mono fun _ hT => (exact_cost hs hl hh hT).symm

theorem bound (hs : StripEntropy S b) (hw : 0 < w) (hl : 0 < l) (hh : 0 < h)
    (hcost : ∀ T > (0:ℝ), charge S (block w 0 h) (block w (-l) 0) (block w (-l-T) (-l)) ≤ B) :
    stripCost S w (l+h) - stripCost S w l - h*stripRate S w ∈ Icc 0 B := by
  have ht := limit hs hw hl hh
  refine ⟨ge_of_tendsto ht ?_,le_of_tendsto ht ((eventually_gt_atTop 0).mono hcost)⟩
  filter_upwards with T
  refine charge_nonneg hs.submod (window_block ..) (window_block ..) (disjoint_left.mpr ?_)
  intro z hz hz'
  exact (hz'.2.1.trans (neg_lt_zero.mpr hl)).not_ge hz.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Reach
end
