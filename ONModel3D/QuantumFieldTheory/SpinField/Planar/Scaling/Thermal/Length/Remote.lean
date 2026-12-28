module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Window

/-! The finite graph with its distant endpoint wired has the
same local two-point majorant as an ordinary free graph. The
factor measuring the necessary separation is fixed for the band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open Arrival (place place_eq)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open Weak (zone zone_mem center_norm right mergedGraph sample)

variable {β : ℝ} {s N i H r : ℕ} {z : Site}

theorem separate (hs : r ≤ s) {w : Site} (hw : w ∈ box (3*s)) (x : ↥(box N))
    (hx : x ∈ right s N) : (r : ℝ) ≤ 4 * ‖x.val - w‖ := by
  have ha := mem_box_norm.mp (Weak.mem_right.mp hx)
  have hb := mem_box_norm.mp hw
  have hc := norm_le_norm_sub_add (Wire.center s) x.val
  rw [center_norm,norm_sub_rev] at hc
  push_cast at hb
  have he := norm_le_norm_sub_add x.val w
  linarith only [ha,hb,hc,he,Nat.cast_nonneg (α := ℝ) s,(Nat.cast_le (α := ℝ)).mpr hs]

theorem Cover.merged (h : Cover H) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hi : Weak.Peak β i) (hs : H*2^i ≤ s) (hN : 3*s ≤ N) (hz : z ∈ zone s (2^i))
    {q : Option ↥(box N) → ℝ} (hq : q ≤ 1)
    (u : Site) (hu : u ∈ box (3*2^i)) (v : Site) (hv : v ∈ box (3*2^i)) :
    response (mergedGraph (in_band hb).1.le s N) q (sample N (z+u)) (sample N (z+v)) ≤
      2 * spinTwoPoint (XY.freeState β) (v-u) := by
  have he (w : Site) (hw : w ∈ box (3*s)) : (0 : Site) + w ∈ box N := by
    rw [zero_add]
    exact Critical.Cut.box_subset hN hw
  have hp (w : Site) (hw : w ∈ box (3*2^i)) : (place N 0 (z+w)).val = z+w := by
    rw [place_eq he _ (zone_mem hz hw),zero_add]
  rw [mergedGraph,Weak.right_eq]
  refine h β hb i hi N (right s N) z (fun w => place N 0 (z+w)) hp ?_ q hq u hu v hv
  intro w hw x hx
  rw [hp w hw]
  exact separate hs (zone_mem hz hw) x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
