module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Admissible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed outer sphere can be combined with an arbitrary shrinking inner sphere. The resulting local difference has no smooth cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Filter MeasureTheory Set
open UniqueCFT.Rigidity.Profile (Vector)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open Insertion
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s t ε : ℝ} {f g : Vector → E}


def annulus (r t : ℝ) := {z : Vector | t < radius z ∧ radius z ≤ r}

theorem measurable_annulus (r t : ℝ) : MeasurableSet (annulus r t) := by
  have hc : Continuous (fun z : Vector => radius z) := by unfold radius; fun_prop
  exact (measurableSet_lt measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const)

def cut (r t : ℝ) (f : Vector → E) (z : Vector) := (hole r z - hole t z) • f z

theorem cut_indicator (h : t ≤ r) (f : Vector → E) :
    cut r t f = (annulus r t).indicator f := by
  funext z
  by_cases ht : radius z ≤ t
  · rw [cut,hole,hole,ite_eq_left ht,ite_eq_left (ht.trans h),sub_self,zero_smul,
      indicator_of_notMem (show z ∉ annulus r t from fun hz => ht.not_gt hz.1)]
  by_cases hr : radius z ≤ r
  · rw [cut,hole,hole,ite_eq_right ht,ite_eq_left hr,sub_zero,one_smul,
      indicator_of_mem (show z ∈ annulus r t from ⟨not_le.mp ht,hr⟩)]
  rw [cut,hole,hole,ite_eq_right ht,ite_eq_right hr,sub_zero,zero_smul,
    indicator_of_notMem (show z ∉ annulus r t from fun hz => hr hz.2)]

theorem cut_adjust (ε r t : ℝ) (f : Vector → E) :
    cut r t f = adjust ε t f - adjust ε r f := by
  funext z
  rw [Pi.sub_apply,cut,adjust,adjust,← sub_smul,mask,mask,sub_sub_sub_cancel_left]

theorem cut_integrable (hf : ContinuousOn f (puncture s)) (hr : 0 < r)
    (ht : 0 < t) (hs : r < s) (hts : t < s) : Integrable (cut r t f) := by
  rw [cut_adjust (s/4)]
  have hp : 0 < s/4 := by linarith
  exact (adjust_local hp ht (max_lt (by linarith) hts) hf).sub
    (adjust_local hp hr (max_lt (by linarith) hs) hf)

theorem cut_split (r s t : ℝ) (f : Vector → E) :
    cut r t f = cut r s f + cut s t f := by
  funext z
  rw [Pi.add_apply,cut,cut,cut,← add_smul,sub_add_sub_cancel]

theorem cut_eq (h : t ≤ r) (f : Vector → E) :
    (∫ z, cut r t f z) = ∫ z in annulus r t, f z := by
  rw [cut_indicator h,integral_indicator (measurable_annulus _ _)]


theorem cut_limit {a : ℝ → ℝ} (ha : Shrinks a) (hr : 0 < r) (hs : r < s)
    (hf : IntegrableOn f (puncture s)) :
    Tendsto (fun t => ∫ z, cut r (a t) f z) (𝓝[>] 0)
      (𝓝 (∫ z, (annulus r 0).indicator f z)) := by
  have hi : Integrable ((annulus r 0).indicator f) := by
    refine (hf.mono_set ?_).integrable_indicator (measurable_annulus _ _)
    intro z hz
    exact ⟨by linarith only [hz.1,radius_le_norm z],
      lt_of_le_of_lt ((norm_le_radius _).trans hz.2) hs⟩
  have hh (t : ℝ) (ht : 0 < a t) (hl : a t ≤ r) :
      cut r (a t) f = (annulus r (a t)).indicator ((annulus r 0).indicator f) := by
    rw [cut_indicator hl,indicator_indicator,inter_eq_self_of_subset_left]
    exact fun z hz => ⟨ht.trans hz.1,hz.2⟩
  have hu := ha.tendsto.eventually (gt_mem_nhds hr)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · filter_upwards [ha.pos,hu] with t ht hl
    rw [hh t ht hl.le]
    exact hi.aestronglyMeasurable.indicator (measurable_annulus _ _)
  · filter_upwards [ha.pos,hu] with t ht hl
    rw [hh t ht hl.le]
    exact .of_forall fun z => norm_indicator_le_norm_self _ _
  refine .of_forall fun z => tendsto_const_nhds.congr' ?_
  by_cases hz : z ∈ annulus r 0
  · filter_upwards [ha.pos,hu,ha.tendsto.eventually (gt_mem_nhds hz.1)] with t ht hl h
    rw [hh t ht hl.le,indicator_of_mem (show z ∈ annulus r (a t) from ⟨h,hz.2⟩)]
  filter_upwards [ha.pos,hu] with t ht hl
  rw [hh t ht hl.le]
  by_cases he : z ∈ annulus r (a t)
  · rw [indicator_of_mem he]
  rw [indicator_of_notMem he,indicator_of_notMem hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
