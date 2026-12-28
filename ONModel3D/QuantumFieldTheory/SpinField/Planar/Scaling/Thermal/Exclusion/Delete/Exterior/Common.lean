module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Compare

/-! Compare two exterior sources on the same lattice and at the same
width by projecting them onto the same separating plane. The limiting
adjoint estimate is uniform over all Borel probes of unit cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame)
open Detection.Mixing (borel Priced Tested Projection)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
    [CompleteSpace P.E] {K : Family N Detection.Positive.Axial.width}
    {d b B y s : ℝ} {ξ : ℝ → P.E} {T : ℝ → P.E →L[ℝ] P.E}

variable {C : Frame P (u : Filter ι)}

theorem Axis.compare (h : Axis C T ξ N d b B) (hk : PointField C ξ d K)
    (ht : Current.BoundedTwist) (hn : Tendsto N ↑u atTop) :
    Compare ↑u atTop N (shifted N K d) d := by
  intro s hs ε hε
  have hb : 0 < b := lt_trans (by norm_num) h.separation
  have hbs := mul_pos hb hs
  obtain ⟨hr,hp⟩ := split_radius hn hs h.separation
  let p (i : ι) := ⌊b*s * N i⌋₊
  let v (y : ℝ) := y^(2*d) • ξ (y-b*s)
  let U := adjoint (T (b*s))
  let w := s^d • Exterior.curve ξ d b 0
  have hv : Tendsto (fun y => U (v y)) atTop (𝓝 w) := h.curve.converges hb hs
  have he := Metric.tendsto_nhds.mp hv (ε/4/B) (by have := h.price; positivity)
  filter_upwards [eventually_gt_atTop (b*s),he] with y hy he₁
  filter_upwards [eventually_gt_atTop (b*s),he] with z hz he₂
  have hh : B * ‖U (v y-v z)‖ < ε/2 := by
    rw [map_sub,← dist_eq_norm]
    have h₁ := (lt_div_iff₀' h.price).mp he₁
    have h₂ := (lt_div_iff₀' h.price).mp he₂
    have h₃ := mul_le_mul_of_nonneg_left (dist_triangle (U (v y)) w (U (v z))) h.price.le
    rw [dist_comm w,mul_add] at h₃
    linarith only [h₁,h₂,h₃]
  have hj := tested_uniform (h.test s hs) ht hr hp (h.injective _ hbs) h.price.le _ hh
  have hq : Tendsto Prod.snd ((atTop : Filter ℕ).curry ↑u) (u : Filter ι) :=
    tendsto_snd.mono_left curry_le_prod
  have hδ : 0 < ε/4 := by positivity
  filter_upwards [hk.replace ht hn hbs hy (radius_limit hn hbs) hr hp hδ,
    hk.replace ht hn hbs hz (radius_limit hn hbs) hr hp hδ,hq.eventually hj]
    with i hi hi' hi'' F hF hd hc
  have hf : Allowed ⌊s * N i.2⌋₊ F := ⟨hF,hd,hc⟩
  let L (a : ℝ) := ⟪borel (p i.2) F,C.lift i.2 (v a)⟫_ℝ
  have hl : |L y-L z| ≤ ε/2 := by
    unfold L
    rw [← inner_sub_right,← map_sub]
    exact hi'' F hf
  have h₁ := hi F hf
  have h₂ := hi' F hf
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (L y) _).trans ((add_le_add h₁
    ((abs_sub_le _ (L z) _).trans (add_le_add hl h₂))).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
