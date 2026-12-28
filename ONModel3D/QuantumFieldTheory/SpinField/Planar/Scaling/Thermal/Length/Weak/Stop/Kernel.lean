module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Law

/-! An ordinary bridge with finitely many possible terminals and a
nonnegative test of its final radii. Terminal windows may be sampled
with multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Stop

variable {I E D α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (T : Finset D) (P : D → I) {r : I → ℝ} {F H : (I → ℝ) → ℝ≥0∞}

def flow (F : (I → ℝ) → ℝ≥0∞) (a : I) (r : I → ℝ) : ℝ≥0∞ :=
  ∑ v ∈ T, Marked.total G r a (P v) F

theorem measurable_flow (hf : Measurable F) (a : I) :
    Measurable (flow G T P F a) :=
  Finset.measurable_sum T fun v _ =>
    Measurable.tsum fun w => Marked.measurable_read G a (P v) hf w

theorem flow_one (hr : 0 ≤ r) (a : I) :
    flow G T P 1 a r = ENNReal.ofReal (∑ v ∈ T, response G r a (P v)) := by
  rw [flow,ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..)]
  exact Finset.sum_congr rfl fun _ _ => Marked.total_one G hr _ _

theorem flow_mono (hr : 0 ≤ r) (hf : Measurable F) (hh : Measurable H)
    (h : ∀ s, 0 ≤ s → s ≤ r → F s ≤ H s) (a : I) :
    flow G T P F a r ≤ flow G T P H a r := by
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Marked.law_total G r a (P v) hf,Marked.law_total G r a (P v) hh]
  exact lintegral_mono_ae ((Marked.law_bound G _ _ hr).mono fun _ hv => h _ hv.1 hv.2)

theorem flow_add (r : I → ℝ) (hf : Measurable F) (hh : Measurable H) (a : I) :
    flow G T P (fun s => F s + H s) a r = flow G T P F a r + flow G T P H a r := by
  rw [flow,flow,flow,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Marked.law_total G r a (P v) (f := fun s => F s + H s) (hf.add hh),Marked.law_total G r a (P v) hf,
    Marked.law_total G r a (P v) hh]
  exact lintegral_add_left (hf.comp (measurable_pi_apply 0)) _

theorem flow_sum (r : I → ℝ) (Z : Finset α) (w : α → ℝ≥0∞)
    {M : α → (I → ℝ) → ℝ≥0∞} (hm : ∀ z, Measurable (M z)) (a : I) :
    flow G T P (fun s => ∑ z ∈ Z, w z * M z s) a r =
      ∑ z ∈ Z, w z * flow G T P (M z) a r := by
  have hf : Measurable (fun s => ∑ z ∈ Z, w z * M z s) :=
    Finset.measurable_sum _ fun z _ => (hm z).const_mul _
  unfold flow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Z)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Marked.law_total G r a (P v) hf,
    lintegral_finsetSum Z (f := fun z (h : History I) => w z * M z (h 0))
      (fun z _ => ((hm z).comp (measurable_pi_apply 0)).const_mul _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Marked.law_total G r a (P v) (hm z)]
  exact lintegral_const_mul _ ((hm z).comp (measurable_pi_apply 0))

theorem flow_lower (hr : 0 ≤ r) (hf : Measurable F) (hF : Antitone F) (a : I) :
    F r * flow G T P 1 a r ≤ flow G T P F a r := by
  rw [flow,flow,Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Marked.law_total G r a (P v) hf, Marked.total_one G hr,
    ← Marked.law_mass G a (P v) hr,← lintegral_const]
  exact lintegral_mono_ae ((Marked.law_bound G _ _ hr).mono fun _ hv => hF hv.2)

theorem flow_pos (hr : 0 ≤ r) {a : I} (ha : 0 < r a)
    {v : D} (hv : v ∈ T) (he : a = P v) : 0 < flow G T P 1 a r := by
  rw [flow_one G T P hr]
  apply ENNReal.ofReal_pos.mpr
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t => response G r a (P t))
    (fun _ _ => response_nonneg ..) hv)
  rw [← he,response_self G hr]
  exact ha

end Stop
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
