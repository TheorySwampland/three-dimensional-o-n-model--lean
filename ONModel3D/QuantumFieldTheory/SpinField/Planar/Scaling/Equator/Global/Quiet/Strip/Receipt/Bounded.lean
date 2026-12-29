module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt.Bill

/-! Both unweighted angular readings are uniformly bounded and measurable in the ratio and radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Real Loop.Probe.Tip.Chart
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop.Probe

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

theorem bill_measurable (S : Finset Sweep.Site → ℝ) (j : End) (u b a : ℝ) :
    Measurable (Function.uncurry (bill S j u b a)) := by
  let κ : (ℝ × ℝ) × ℝ → ℝ := fun x => x.1.1
  let r : (ℝ × ℝ) × ℝ → ℝ := fun x => x.1.2
  have hk : Measurable κ := measurable_fst.comp measurable_fst
  have hr : Measurable r := measurable_snd.comp measurable_fst
  have hR := hk.mul hr
  have ha {v : (ℝ × ℝ) × ℝ → ℝ} (hv : Measurable v) :=
    angular_graph S (hR.add hr) hr (measurable_const (a := u)) hv
  cases j
  · exact ((ha measurable_snd).sub (measurable_mixed S hr hR
      (measurable_const (a := b)) measurable_snd)).abs.stronglyMeasurable.integral_prod_right.measurable
  exact ((ha ((measurable_const (a := π)).sub measurable_snd)).sub (measurable_same S hr
    (hR.add (hr.const_mul 2)) (measurable_const (a := b)) measurable_snd)).abs.stronglyMeasurable.integral_prod_right.measurable

theorem bill_bound (hs : StripEntropy S M) (j : End) (u b a : ℝ) :
    ∃ B : ℝ, ∀ κ r, bill S j u b a κ r ∈ Icc 0 B := by
  refine ⟨∫ _θ in Ioo (0:ℝ) a, M+M,fun κ r => ?_⟩
  unfold bill
  refine ⟨integral_nonneg fun _ => abs_nonneg _,?_⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs,abs_abs]
  apply (abs_sub ..).trans
  exact add_le_add (angular_bound hs.site ..) (by
    cases j <;> exact TwoSided.pressure_bound hs.site _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
