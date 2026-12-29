module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Volume

/-! A neighborhood of the marked prefix is measurable. Its size
at the end of a path is bounded by the preceding sum of true hits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open NonGaussian.Long.Cone.Order
open Current.Twist.Row.Aperture.Late (tube tube_seen touched measurable_touched supported volume_sites)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Chosen renaming volume → content
open Prediction (observedSites)
variable {N i j : ℕ} {V : Annulus} {δ : ℝ}

def whole (j N : ℕ) (X : Reading ↥(box N)) :=
  ENNReal.ofReal (Contact.unit ν j) * final (Clock.graph τ N) (ends j) [] (ends j) X 1

theorem tube_word (V : Annulus) (i j : ℕ) (a b y : ↥(box N)) (w : List ↥(box N)) :
    Marked.read (Clock.graph τ N) 1 a b (touched V i j y) w ≤
      if ∃ z ∈ w, z.val - y.val ∈ box (2^i) then Bridge.ordinary (Clock.graph τ N) 1 a b w else 0 := by
  let g := Clock.graph τ N
  let c : ℝ≥0∞ := if ∃ z ∈ w, z.val - y.val ∈ box (2^i) then 1 else 0
  have he : (if ∃ z ∈ w, z.val - y.val ∈ box (2^i) then Bridge.ordinary g 1 a b w else 0) =
      c * Bridge.ordinary g 1 a b w := by simp only [c,ite_mul,one_mul,zero_mul]
  rw [he]
  refine (ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top g 1)).mp ?_
  rw [← bare_word g (measurable_touched V i j y),mul_left_comm (Z g 1),
    ← bare_vacuum,mul_left_comm c,← integrate_smul w (measurable_Z g)]
  apply mul_le_mul_right
  refine supported w zero_le_one fun s _ _ hs => ?_
  rw [Pi.mul_apply,touched]
  split
  · rename_i hy
    obtain ⟨_,z,hz,h⟩ := hy
    rw [show c = 1 from ite_eq_left ⟨z,(hs z).mp h,hz⟩,one_mul,mul_one]
  simp

theorem tube_law (V : Annulus) (i j : ℕ) (a b y : ↥(box N)) :
    (∫⁻ t, touched V i j y (t 0) ∂Marked.law (Clock.graph τ N) 1 a b) ≤
      hit τ N i y.val (a.val,b.val) := by
  rw [← Marked.law_total _ _ _ _ (measurable_touched V i j y),hit_eq]
  exact tsum_le_tsum (tube_word τ V i j a b y)

theorem tube_price (V : Annulus) (i : ℕ) (a b : ↥(box N))
    (hN : (V.C+2)*2^j ≤ N) :
    (∫⁻ t, ENNReal.ofReal (((2:ℝ)^j)^3) * content j (tube V i j (t 0))
      ∂Marked.law (Clock.graph τ N) 1 a b) ≤
      ∑ y ∈ Contact.region V j, hit τ N i y (a.val,b.val) := by
  simp only [volume_sites]
  rw [Contact.region,Current.Twist.Row.Aperture.Chosen.site_sum (Current.Twist.Row.Aperture.Chosen.box_in hN),lintegral_finsetSum _
    (fun y _ => show Measurable fun t : History ↥(box N) => touched V i j y (t 0) from
      (measurable_touched V i j y).comp (measurable_pi_apply 0))]
  exact Finset.sum_le_sum fun y _ => tube_law τ V i j a b y

theorem whole_tube (hN : (V.C+2)*2^j ≤ N) (hδ : 0 ≤ δ)
    (hh : ENNReal.ofReal (Contact.unit ν j) *
      (∑ y ∈ Contact.region V j, ∑ e ∈ Contact.window j, hit τ N i y e) ≤
        ENNReal.ofReal (δ * ((2:ℝ)^j)^3)) :
    whole τ j N (fun s => content j (tube V i j s)) ≤ ENNReal.ofReal δ := by
  have hb : 2^j ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < V.C+2 by omega)).trans hN
  have hm := Current.Twist.Row.Aperture.Chosen.volume_measurable (tube_seen (N := N) V i j) j
  let D := ENNReal.ofReal (((2:ℝ)^j)^3)
  have hd : D ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.mul_le_mul_iff_right hd ENNReal.ofReal_ne_top).mp
  rw [ENNReal.ofReal_mul hδ,mul_comm (ENNReal.ofReal δ),Finset.sum_comm] at hh
  refine le_trans ?_ hh
  rw [whole,mul_left_comm D,← final_scale _ hm,final_law _ (hm.const_mul D)]
  refine mul_le_mul_right ?_ _
  rw [Current.Twist.Row.Aperture.Chosen.window_sum hb]
  simp only [ends,Current.Twist.Row.Aperture.Chosen.sum_weight]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => tube_price τ V i a b hN
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
