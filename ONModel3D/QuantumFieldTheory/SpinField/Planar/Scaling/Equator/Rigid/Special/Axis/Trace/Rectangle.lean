module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! A compact spacetime support admits one common small scale at which
the entire coordinate rectangle of each spatial bump lies in the region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open MeasureTheory Filter Margin Vacuum Set
open Critical.Rotation (EnergyPoint Plane)
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open Equator.Loop.Time.Light.Plane (rectangle mem_rectangle)
open Turn (Event)

private theorem close_rect {r : ℝ} (hr : 0 < r) {y : Plane} {z : ℂ}
    (hz : z ∈ rectangle ⟨y 1 - r/2,y 0 - r/2⟩ ⟨y 1 + r/2,y 0 + r/2⟩) :
    ‖(WithLp.toLp 2 ![z.im,z.re] : Plane) - y‖ < r := by
  rw [mem_rectangle] at hz
  dsimp only at hz
  have ha : |z.im - y 0| ≤ r/2 :=
    abs_le.mpr ⟨by linarith only [hz.1.2],by linarith only [hz.2.2]⟩
  have hb : |z.re - y 1| ≤ r/2 :=
    abs_le.mpr ⟨by linarith only [hz.1.1],by linarith only [hz.2.1]⟩
  apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change ‖z.im - y 0‖^2 + ‖z.re - y 1‖^2 < r^2
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) ha 2)
    (pow_le_pow_left₀ (abs_nonneg _) hb 2)).trans_lt (by nlinarith [sq_pos_of_pos hr])

theorem rectangles {U : Region} (ho : IsOpen U) {f : Event → ℝ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ location 0 ⁻¹' U) :
    ∀ᶠ n in atTop, ∀ p ∈ tsupport f, ∃ d e : ℂ,
      (∀ x ∈ tsupport (bump n p.2), (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) ∧
      ∀ z ∈ rectangle d e, ofSpaceTime p.1 z.im z.re ∈ U := by
  have hh : Continuous (location 0) := by
    unfold location ofSpaceTime
    fun_prop
  obtain ⟨r,hr,he⟩ := hc.isCompact.exists_thickening_subset_open (ho.preimage hh) hs
  filter_upwards [spatialWindow_shrinks (r/2) (half_pos hr)] with n hn p hp
  refine ⟨⟨p.2 1 - r/2,p.2 0 - r/2⟩,⟨p.2 1 + r/2,p.2 0 + r/2⟩,?_,?_⟩
  · intro x hx
    change x ∈ tsupport (spatialWindow n ∘ Homeomorph.subRight p.2) at hx
    rw [tsupport_comp_eq_preimage] at hx
    change x - p.2 ∈ tsupport (spatialWindow n) at hx
    have hx' : ‖x - p.2‖ < r/2 := by
      simpa only [Metric.mem_ball,dist_zero_right] using hn hx
    have h (i : Fin 2) : p.2 i - r/2 ≤ x i ∧ x i ≤ p.2 i + r/2 := by
      have h' : ‖x i - p.2 i‖ ≤ r/2 := (PiLp.norm_apply_le (x - p.2) i).trans hx'.le
      rw [Real.norm_eq_abs,abs_le] at h'
      constructor <;> linarith only [h'.1,h'.2]
    exact ⟨⟨(h 1).1,(h 0).1⟩,(h 1).2,(h 0).2⟩
  · intro z hz
    let y : Plane := WithLp.toLp 2 ![z.im,z.re]
    have hxy : (p.1,y) ∈ location 0 ⁻¹' U := by
      apply he
      refine Metric.mem_thickening_iff.mpr ⟨p,hp,?_⟩
      rw [Prod.dist_eq,dist_self,max_lt_iff,dist_eq_norm]
      exact ⟨hr,close_rect hr hz⟩
    change ofSpaceTime (0 + p.1) z.im z.re ∈ U at hxy
    rwa [zero_add] at hxy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
