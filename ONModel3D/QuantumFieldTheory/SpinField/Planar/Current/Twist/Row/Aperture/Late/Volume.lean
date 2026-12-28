module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Whole

/-! The marked neighborhood is chosen from the radii of the prefix. Its
terminal mean volume is bounded by the ordinary hit sum over the same sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Prediction (observedSites)
open Chosen (whole volume)
variable {N i j : ℕ} {V : Annulus} {ν : Law} {δ : ℝ}

theorem volume_sites (V : Annulus) (i j : ℕ) (s : ↥(box N) → ℝ) :
    ENNReal.ofReal (((2:ℝ)^j)^3) * volume j (tube V i j s) =
      ∑ y ∈ observedSites (box N) (Contact.region V j), touched V i j y s := by
  rw [Chosen.volume_count,ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top]
  have he : (Finset.univ.filter (fun y => y ∈ tube V i j s)) =
      (observedSites (box N) (Contact.region V j)).filter fun y => y ∈ tube V i j s := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prediction.mem_observedSites]
    exact (and_iff_right_of_imp (fun h => h.1)).symm
  simp only [Long.Cone.Calm.count,he,touched,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]

theorem tube_price (V : Annulus) (i : ℕ) (a b : ↥(box N))
    (hN : (V.C+2)*2^j ≤ N) :
    (∫⁻ t, ENNReal.ofReal (((2:ℝ)^j)^3) * volume j (tube V i j (t 0))
      ∂Marked.law (graph N) 1 a b) ≤
      ∑ y ∈ Contact.region V j, Cover.hit N i y (a.val,b.val) := by
  simp only [volume_sites]
  rw [Contact.region,Chosen.site_sum (Chosen.box_in hN),lintegral_finsetSum _
    (fun y _ => show Measurable fun t : History ↥(box N) => touched V i j y (t 0) from
      (measurable_touched V i j y).comp (measurable_pi_apply 0))]
  exact Finset.sum_le_sum fun y _ => tube_law V i j a b y

theorem whole_tube (hN : (V.C+2)*2^j ≤ N) (hδ : 0 ≤ δ)
    (hh : ENNReal.ofReal (Contact.unit ν j) *
      (∑ y ∈ Contact.region V j, ∑ e ∈ Contact.window j, Cover.hit N i y e) ≤
        ENNReal.ofReal (δ * ((2:ℝ)^j)^3)) :
    whole ν j N (fun s => volume j (tube V i j s)) ≤ ENNReal.ofReal δ := by
  have hb : 2^j ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < V.C+2 by omega)).trans hN
  have hm := Chosen.volume_measurable (tube_seen (N := N) V i j) j
  let D := ENNReal.ofReal (((2:ℝ)^j)^3)
  have hd : D ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.mul_le_mul_iff_right hd ENNReal.ofReal_ne_top).mp
  rw [ENNReal.ofReal_mul hδ,mul_comm (ENNReal.ofReal δ),Finset.sum_comm] at hh
  refine le_trans ?_ hh
  rw [whole,mul_left_comm D,← final_scale _ hm,final_law _ (hm.const_mul D)]
  refine mul_le_mul_right ?_ _
  rw [Chosen.window_sum hb]
  simp only [ends,Chosen.sum_weight]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => tube_price V i a b hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
