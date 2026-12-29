module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Force.Geometry
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {T R H L b : ℝ}

def probeValue (S : Finset Sweep.Site → ℝ) (T R : ℝ) (B : Set ℂ) (z : ℂ) :=
  TwoSided.inside S (history (X T R) B (fun w => -w.re) z) z

theorem measurable_probeValue (S : Finset Sweep.Site → ℝ) (T R : ℝ) {B : Set ℂ}
    (hb : MeasurableSet B) : Measurable (probeValue S T R B) :=
  measurable_inside S (K := history (X T R) B (fun w => -w.re))
    (measurable_history (window_X T R).measurable hb Complex.measurable_re.neg) measurable_id'

theorem untied_X (T R : ℝ) : Untied (X T R) (fun w => -w.re) := by
  filter_upwards with z
  filter_upwards [ae_avoid_line z 1 0 z.re (.inl one_ne_zero)] with a ha i hi _
  simpa only [one_mul,zero_mul,add_zero,ne_eq,neg_inj] using ha i hi

theorem advance_limit (hs : StripEntropy S b) (T R : ℝ) {B : Set ℂ}
    (hd : Disjoint (X T R) B)
    (hw : ∀ L : ℝ, Sweep.Window (B ∩ {z : ℂ | z.re < L})) :
    Tendsto (fun L : ℝ => average S ((B ∩ {z : ℂ | z.re < L}) ∪ X T R) -
      average S (B ∩ {z : ℂ | z.re < L})) atTop (𝓝 (∫ z in X T R, probeValue S T R B z)) := by
  let C (L : ℝ) := B ∩ {z : ℂ | z.re < L}
  have hx := window_X T R
  have : IsFiniteMeasure (volume.restrict (X T R)) :=
    isFiniteMeasure_restrict.mpr hx.bounded.measure_lt_top.ne
  have h : Tendsto (fun L : ℝ => ∫ z in X T R, probeValue S T R (C L) z) atTop
      (𝓝 (∫ z in X T R, probeValue S T R B z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => b)
    · exact .of_forall fun L => (measurable_probeValue S T R (hw L).measurable).aestronglyMeasurable
    · exact .of_forall fun _ => .of_forall fun _ => by
        rw [Real.norm_eq_abs]
        exact inside_bound hs.site _ _
    · exact integrable_const _
    refine .of_forall fun z => tendsto_inside hs.submod hs.site
      (fun L => (window_history hx (hw L) Complex.measurable_re.neg z).measurable)
      (.of_forall fun _ => union_subset_union_left _ inter_subset_left) ?_ z
    intro w hw'
    filter_upwards [eventually_gt_atTop w.re] with L hl
    exact hw'.imp_left fun h => ⟨h,hl⟩
  refine h.congr' (.of_forall fun L => ?_)
  have ha := bounded_sweep hs.submod hs.translate hs.site hx (hw L)
    (hd.mono_right inter_subset_left) Complex.measurable_re.neg (untied_X T R)
  refine (integral_congr_ae ?_).trans ha.symm
  filter_upwards with z
  exact inside_finite hs.submod hs.site (window_history hx (hw L) Complex.measurable_re.neg z) z

theorem charge_limit (hs : StripEntropy S b) (T H : ℝ) (hr : 0 < R) :
    Tendsto (fun L => charge S (X T R) (cutD T L) (cutZ H R L)) atTop
      (𝓝 ((∫ z in X T R, probeValue S T R (D T) z) -
         (∫ z in X T R, probeValue S T R (D T ∪ Z H R) z))) := by
  have hd : Disjoint (X T R) (D T) := disjoint_left.mpr fun _ h h' => h.1.2.not_gt h'.1
  have hz : Disjoint (X T R) (Z H R) :=
    disjoint_left.mpr fun _ h h' => h.1.2.not_gt (hr.trans h'.1)
  have hu (L : ℝ) : (D T ∪ Z H R) ∩ {z : ℂ | z.re < L} = cutD T L ∪ cutZ H R L :=
    union_inter_distrib_right ..
  have ha := advance_limit hs T R hd (window_cutD T)
  have hb := advance_limit hs T R (disjoint_union_right.mpr ⟨hd,hz⟩)
    (fun L => by rw [hu];exact (window_cutD T L).union (window_cutZ H R L hr))
  refine (ha.sub hb).congr' (.of_forall fun L => ?_)
  dsimp only
  rw [Slot.charge_eq S (window_X T R) (window_cutD T L) (window_cutZ H R L hr),hu]
  change average S (cutD T L ∪ X T R) - average S (cutD T L) -
    (average S (cutD T L ∪ cutZ H R L ∪ X T R) - average S (cutD T L ∪ cutZ H R L)) = _
  rw [union_comm (X T R),union_assoc (cutD T L) (X T R),union_comm (X T R),union_assoc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Force
end
