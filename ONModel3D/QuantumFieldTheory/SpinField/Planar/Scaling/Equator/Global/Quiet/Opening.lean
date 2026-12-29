module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Faint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Opening the annular condition costs arbitrarily little, uniformly
in every allowed frame of a fixed clearance. First choose the four
boxes, then narrow only the slit, and finally take large lattice radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Set Filter MeasureTheory StatisticalMechanics
open scoped Topology
open Plane (entropy)
open NonGaussian (betaChi)
open Price (slit Shape)
open Arm.Slot (charge)
open Arm.Opening.Guard (thin_of_germ germ dense corner island readings)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {d ε : ℝ}

theorem cost (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ {R : ℝ} {b : Prop} {A B T : Set ℂ},
      Shape R r d b A B T →
        charge (entropy ν) (A ∪ T) (B \ slit B (e*(4*r))) (slit B (e*(4*r))) ≤ ε := by
  obtain ⟨p₀,C,h₀,hC,hl⟩ := Contact.local_of
    (Shoulder.bound hν (by norm_num : (0:ℝ) < 3/4) (by norm_num))
  obtain ⟨p,⟨hp,hpp⟩,hc⟩ := Contact.Ends.choose h₀
    (by norm_num : (0:ℝ) < 3/4/32) (show 0 < ε/8 by positivity) C
  let a := min (d/4096) (p*d/512)
  have ha : 0 < a := by unfold a; positivity
  have hsl := Arm.Opening.Guard.slit hν (dense hν)
  have h₁ := section_bound hν (thin_of_germ hν (germ hν)) hsl (corner hν) ha
  have hi := island hν hsl Prior.Sheet.moment Prior.small_bound
  have hn := narrow hν readings hi h₁ ha (show 0 < ε/4 by positivity)
  have ht : Tendsto (fun r : ℝ => 4*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [hn,Ioo_mem_nhdsGT ha] with e hn he
  filter_upwards [ht.eventually hn] with r hr R b A B T g
  let v := a*(4*r)
  have hL := mul_pos (show (0:ℝ) < 4 by norm_num) g.positive
  have hv : 0 < v := mul_pos ha hL
  have hw : e*(4*r) ≤ v := mul_le_mul_of_nonneg_right he.2.le hL.le
  have h₂ : 1024*v ≤ d*r := by
    have h : a ≤ d/4096 := min_le_left ..
    unfold v
    linarith only [mul_le_mul_of_nonneg_right h g.positive.le]
  have h₃ : 128*v ≤ p*(d*r) := by
    have h : a ≤ p*d/512 := min_le_right ..
    unfold v
    linarith only [mul_le_mul_of_nonneg_right h g.positive.le]
  have h₄ : 2*v ≤ d*r := by linarith only [hv,h₂]
  have h₅ := window_prior g.base R r v (e*(4*r))
  have h₆ := hr _ (fun u hu => crossing g rfl h₂ hu) h₅
  have h₇ := window_slit g.base (e*(4*r))
  have hs := Plane.strip hν
  have hb := Plane.box hν
  have h₈ := after hb (g.first.union g.last) g.base h₇ h₅ (Arm.Slot.window_seam ..)
    (disjoint_union_left.mpr ⟨g.left,g.right⟩) inter_subset_left
    (slit_inside g (hw.trans (by linarith only [h₄,hv]))) inter_subset_left
    inter_subset_left (middle_gap g h₄ hw) (lip_gap g h₄) h₆
  have h₉ := ends g hs.submod hb.exterior hs.translate hl
    ⟨hp,hpp.trans (min_le_left ..)⟩ hC h₂ h₃ h₅ (fun _ h => ⟨h.1.1,h.2⟩)
  exact h₈.trans (by linarith only [h₉,hc])

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ r : ℝ in atTop, ∀ {R : ℝ} {b : Prop} {A B T : Set ℂ},
      Shape R r d b A B T →
        |charge (entropy ν) A B T - charge (entropy ν) A (B \ slit B (e*(4*r))) T| ≤ ε := by
  filter_upwards [cost hν hd hε] with e he
  filter_upwards [he] with r hr R b A B T g
  exact (change_le (Plane.strip hν).submod g.first g.base g.last
    (window_slit g.base _) g.left g.right inter_subset_left).trans (hr g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
