module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Target
public import UniqueCFT.Entropy.Pulse.Net
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For small translated spatial windows we may use the causal
development of a disk, even for a test in an arbitrary open region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open MeasureTheory Filter Margin Vacuum Set Metric
open Critical.Rotation (EnergyPoint Plane)
open UniqueCFT.Geometry.Wedge (Point ofSpaceTime shifted)
open UniqueCFT.Geometry.Pulse (develop shadow mem_shadow foot foot_mem)
open Equator.Loop.Time.Light.Plane (rectangle mem_rectangle)
open Turn (Event)

private theorem causal_ball (p : Event) {r : ℝ} :
    develop (ball (⟨p.2 1,p.2 0⟩ : ℂ) r) ⊆
      shifted (ofSpaceTime p.1 0 0) (ball (location 0 p) r) := by
  intro w hw
  let z : ℂ := ⟨w.2.1,w.1⟩
  let y : ℂ := ⟨p.2 1,p.2 0⟩
  have hz : z ∈ shadow w := by
    rw [mem_shadow]
    simp [z,UniqueCFT.Geometry.Wedge.spacelike,UniqueCFT.Geometry.Pulse.plane]
  have h₁ : ‖z - y‖ < r := by rw [← dist_eq_norm]; exact hw hz
  have h₂ : ‖foot w - y‖ < r := by rw [← dist_eq_norm]; exact hw (foot_mem w)
  have ha : |w.1 - p.2 0| < r := (Complex.abs_im_le_norm (z-y)).trans_lt h₁
  have hb : |w.2.1 - p.2 1| < r := (Complex.abs_re_le_norm (z-y)).trans_lt h₁
  have hc : |w.2.2 - p.2 0| < r := (Complex.abs_im_le_norm (foot w-y)).trans_lt h₂
  change dist (w + ofSpaceTime p.1 0 0) (location 0 p) < r
  simp only [location,ofSpaceTime,Prod.dist_eq,Prod.fst_add,Prod.snd_add,Real.dist_eq,max_lt_iff,
    zero_add,add_zero]
  rw [show w.1 + (0 - p.1) - (p.2 0 - p.1) = w.1 - p.2 0 by ring,
    show w.2.2 + p.1 - (p.2 0 + p.1) = w.2.2 - p.2 0 by ring]
  exact ⟨ha,hb,hc⟩

theorem developed {O : Region} (ho : IsOpen O) {f : Event → ℝ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ location 0 ⁻¹' O) :
    ∀ᶠ n in atTop, ∀ p ∈ tsupport f, ∃ (d e y : ℂ) (r : ℝ), 0 < r ∧
      (∀ x ∈ tsupport (bump n p.2), (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) ∧
      rectangle d e ⊆ ball y r ∧ develop (ball y r) ⊆ shifted (ofSpaceTime p.1 0 0) O := by
  have hh : Continuous (location 0) := by
    unfold location ofSpaceTime
    fun_prop
  obtain ⟨r,hr,he⟩ := (hc.isCompact.image hh).exists_thickening_subset_open ho
    (image_subset_iff.mpr hs)
  filter_upwards [spatialWindow_shrinks (r/3) (by positivity)] with n hn p hp
  let y : ℂ := ⟨p.2 1,p.2 0⟩
  refine ⟨⟨p.2 1 - r/3,p.2 0 - r/3⟩,⟨p.2 1 + r/3,p.2 0 + r/3⟩,y,r,hr,?_,?_,?_⟩
  · intro x hx
    change x ∈ tsupport (spatialWindow n ∘ Homeomorph.subRight p.2) at hx
    rw [tsupport_comp_eq_preimage] at hx
    change x - p.2 ∈ tsupport (spatialWindow n) at hx
    have hx' : ‖x - p.2‖ < r/3 := by
      simpa only [mem_ball,dist_zero_right] using hn hx
    have h (i : Fin 2) : p.2 i - r/3 ≤ x i ∧ x i ≤ p.2 i + r/3 := by
      have h' : ‖x i - p.2 i‖ ≤ r/3 := (PiLp.norm_apply_le (x - p.2) i).trans hx'.le
      rw [Real.norm_eq_abs,abs_le] at h'
      constructor <;> linarith only [h'.1,h'.2]
    exact ⟨⟨(h 1).1,(h 0).1⟩,(h 1).2,(h 0).2⟩
  · intro z hz
    rw [mem_rectangle] at hz
    dsimp only at hz
    rw [mem_ball,dist_eq_norm]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    have hl : |(z-y).re| ≤ r/3 := by
      change |z.re - p.2 1| ≤ r/3
      exact abs_le.mpr ⟨by linarith only [hz.1.1],by linarith only [hz.2.1]⟩
    have hu : |(z-y).im| ≤ r/3 := by
      change |z.im - p.2 0| ≤ r/3
      exact abs_le.mpr ⟨by linarith only [hz.1.2],by linarith only [hz.2.2]⟩
    linarith only [hr,hl,hu]
  · intro w hw
    exact he (mem_thickening_iff.mpr ⟨location 0 p,mem_image_of_mem _ hp,
      causal_ball p hw⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
