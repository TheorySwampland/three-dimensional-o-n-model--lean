module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith

/-! Truncate the common step graph at depth H and sweep the left column.
Using a half-open base makes every intermediate history an exact subgraph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b L r w t e d K : ℝ}

variable {H : ℝ} {z : ℂ}

def Y (L r e : ℝ) := {z : ℂ | z.re ∈ Ioo (-L) (-r) ∧ z.im ∈ Ico 0 e}

def U (r d e H : ℝ) := {z : ℂ | z.re ∈ Ico r d ∧ z.im ∈ Ioo (-H) e}

def D_H (L r w t e H : ℝ) := D L r w t e ∩ {z : ℂ | -H < z.im}

theorem measurable_D_H (L r w t e H : ℝ) : MeasurableSet (D_H L r w t e H) :=
  (measurable_D _ _ _ _ _).inter (measurableSet_lt measurable_const Complex.measurable_im)

private theorem boxed {A : Set ℂ} {i j s u : ℝ}
    (hm : MeasurableSet A) (h : ∀ z ∈ A, i ≤ z.re ∧ z.re ≤ j ∧ s ≤ z.im ∧ z.im ≤ u) :
    Sweep.Window A := by
  refine ⟨hm,isBounded_iff_forall_norm_le.mpr ⟨max (-i) j + max (-s) u,?_⟩⟩
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h z hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans h₁,h₂.trans (le_max_right _ _)⟩
  exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans h₃,h₄.trans (le_max_right _ _)⟩

theorem window_Y (L r e : ℝ) : Sweep.Window (Y L r e) :=
  boxed (i := -L) (j := -r) (s := 0) (u := e)
    ((Complex.measurable_re measurableSet_Ioo).inter (Complex.measurable_im measurableSet_Ico))
    (fun _ h => ⟨h.1.1.le,h.1.2.le,h.2.1,h.2.2.le⟩)

theorem window_U (r d e H : ℝ) : Sweep.Window (U r d e H) :=
  boxed (i := r) (j := d) (s := -H) (u := e)
    ((Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ioo))
    (fun _ h => ⟨h.1.1,h.1.2.le,h.2.1.le,h.2.2.le⟩)

theorem window_D_H (L r w t e H : ℝ) : Sweep.Window (D_H L r w t e H) := by
  refine boxed (i := -L) (j := w) (s := -H) (u := max t e) (measurable_D_H ..) ?_
  intro z hz
  refine ⟨hz.1.1.le,hz.1.2.1.le,hz.2.le,hz.1.2.2.le.trans ?_⟩
  unfold height
  split
  · exact le_max_left _ _
  exact le_max_right _ _

theorem untied_Y (L r e : ℝ) : Untied (Y L r e) Complex.im := by
  filter_upwards with z
  filter_upwards [ae_avoid_line z 0 1 z.im (.inr one_ne_zero)] with a ha i hi _
  simpa only [zero_mul,one_mul,zero_add] using ha i hi

theorem disjoint_Y (L r w e H : ℝ) : Disjoint (Y L r e) (D_H L r w 0 e H) := by
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have hh := hz'.1.2.2
  rw [height,ite_eq_left hz.1.2] at hh
  exact hz.2.1.not_gt hh

theorem history_Y (hH : 0 < H) (hr : 0 < r) (hw : r ≤ w) (hz : z ∈ Y L r e) :
    history (Y L r e) (D_H L r w 0 e H) Complex.im z = D_H L r w z.im e H := by
  ext u
  simp only [history,Y,D_H,D,height,mem_union,mem_inter_iff,mem_ofPred_eq,mem_Ioo,mem_Ico] at hz ⊢
  by_cases h : u.re < -r
  · simp only [ite_eq_left h]
    grind
  simp only [h,ite_false]
  grind

theorem finish_Y (hH : 0 < H) (hr : 0 < r) (hw : r ≤ w) (he : 0 < e) (L : ℝ) :
    D_H L r w 0 e H ∪ Y L r e = D_H L r w e e H := by
  ext u
  simp only [Y,D_H,D,height,mem_union,mem_inter_iff,mem_ofPred_eq,mem_Ioo,mem_Ico,ite_self]
  split <;> grind

theorem extend_U (hL : r < L) (hr : 0 < r) (hd : r ≤ d) (t e H : ℝ) :
    D_H L r r t e H ∪ U r d e H = D_H L r d t e H := by
  ext z
  simp only [U,D_H,D,height,mem_union,mem_inter_iff,mem_ofPred_eq,mem_Ioo,mem_Ico]
  split <;> grind

theorem advance (hs : StripEntropy S b) (hH : 0 < H) (hr : 0 < r) (hw : r ≤ w) (he : 0 < e)
    (L : ℝ) :
    average S (D_H L r w e e H) - average S (D_H L r w 0 e H) =
      ∫ z in Y L r e, inside S (D_H L r w z.im e H) z := by
  have hh := bounded_sweep hs.submod hs.translate hs.site (window_Y L r e)
    (window_D_H L r w 0 e H) (disjoint_Y ..) Complex.measurable_im (untied_Y ..)
  rw [finish_Y hH hr hw he] at hh
  refine hh.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (window_Y L r e).measurable] with z hz
  rw [history_Y hH hr hw hz,inside_finite hs.submod hs.site (window_D_H ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Erase
end
