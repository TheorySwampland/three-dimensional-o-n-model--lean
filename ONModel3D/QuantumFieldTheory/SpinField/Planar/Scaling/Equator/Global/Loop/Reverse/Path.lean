module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Test.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Path.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two rounded polygons share their initial disk. Their final
radial interval is paid using only the retained free slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Probe.Straight.Edge
open UniqueCFT.Selection.WingMotion
open UniqueCFT.Entropy.Sweep.Shoulder

variable {S : Finset Sweep.Site → ℝ} {M c l : ℝ} {n : ℕ}

private theorem segment (hs : StripEntropy S M) (hn : 2 ≤ n) (hc : c < 0) (hl : 0 < l)
    (u : ℝ) :
    IntegrableOn (fun z => flow S n (exp (u+l)) (u+c+z)) (Ioo 0 l) ∧
    (∫ z in Ioo 0 l, flow S n (exp (u+l)) (u+c+z)) =
      relative S n (exp (u+l)) (u+l+c) - relative S n (exp (u+l)) (u+c) := by
  have he : u+c+(l + -c) = u+l := by ring
  have hf : u+l+c + -c = u+l := by ring
  obtain ⟨hi,hi'⟩ := variation (S := S) hs hn (add_pos hl (neg_pos.mpr hc)) (u+c)
  obtain ⟨hj,hj'⟩ := variation (S := S) hs hn (neg_pos.mpr hc) (u+l+c)
  rw [he] at hi hi'
  rw [hf] at hj hj'
  have h₁ : IntervalIntegrable (fun z => flow S n (exp (u+l)) (u+c+z)) volume 0 (l + -c) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (add_pos hl (neg_pos.mpr hc)).le).mpr hi
  have h₂ : IntervalIntegrable (fun z => flow S n (exp (u+l)) (u+c+z)) volume l (l + -c) :=
    h₁.mono_set (by rw [uIcc_of_le (le_add_of_nonneg_right (neg_pos.mpr hc).le),
      uIcc_of_le (add_pos hl (neg_pos.mpr hc)).le]; exact Icc_subset_Icc_left hl.le)
  refine ⟨hi.mono_set (Ioo_subset_Ioo_right (le_add_of_nonneg_right (neg_pos.mpr hc).le)),?_⟩
  have h₀ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).mpr
    (hi.mono_set (Ioo_subset_Ioo_right (le_add_of_nonneg_right (neg_pos.mpr hc).le)))
  have ha := intervalIntegral.integral_add_adjacent_intervals h₀ h₂
  have hb : (∫ z in l..l + -c, flow S n (exp (u+l)) (u+c+z)) = -relative S n (exp (u+l)) (u+l+c) := by
    have hw := intervalIntegral.integral_comp_add_left (fun z => flow S n (exp (u+l)) (u+c+z)) l
      (a := 0) (b := -c)
    simp only [add_zero,show ∀ z, u+c+(l+z) = u+l+c+z by intro z; ring] at hw
    rw [← hw,intervalIntegral.integral_of_le (neg_pos.mpr hc).le,integral_Ioc_eq_integral_Ioo]
    exact hj'
  rw [hb,intervalIntegral.integral_of_le (add_pos hl (neg_pos.mpr hc)).le,
    integral_Ioc_eq_integral_Ioo,hi',intervalIntegral.integral_of_le hl.le,
    integral_Ioc_eq_integral_Ioo] at ha
  linarith only [ha]

theorem path (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hn : 2 ≤ n) (hc : c < 0) (hl : 0 < l) (t s : ℝ) :
    let Jc := fun u => relative S n (exp u) (u+c)
    Jc (t+s+l) - Jc (t+s) + π * drift (fun r => freeSlope S (turn n) (t+r)) c l s ≤
      polygonCost S n (exp (t+s+l)) (exp (t+s+c)) -
        polygonCost S n (exp (t+s)) (exp (t+s+c)) := by
  obtain ⟨hi,hi'⟩ := segment hs hn hc hl (t+s)
  have hj := (local_free hs (turn n) (t+s+c) l).mono_set Ioo_subset_Icc_self
  have hh := integral_mono_ae hi (hj.const_mul (-π))
    (.of_forall fun _ => flow_reverse hs hf he hn _ _)
  rw [integral_const_mul,hi'] at hh
  dsimp only [drift]
  unfold relative at hh ⊢
  simp only [← add_assoc]
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
