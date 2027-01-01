module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Preserve

/-! The corrected sections have a uniform norm bound and take all fixed inputs into the chosen invariant range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter
open scoped Topology

namespace Price

variable {V U Z I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {l : Filter I} {P : I → V →L[ℝ] U} {Q : V →L[ℝ] U}
    {A : U →L[ℝ] Z} {E : Z →L[ℝ] U} {B : Z →L[ℝ] V}

theorem sections (hq : Function.Surjective Q)
    (he : ∀ z, A (E z) = z) (hb : ∀ z, Q (B z) = E z)
    (ht : ∀ x, Tendsto (fun i => P i x) l (𝓝 (Q x)))
    (ha : ∀ᶠ i in l, Interior (P i) A E B) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∃ T : U →L[ℝ] V, ‖T‖ ≤ C ∧
      (∀ x, P i (T x) = x) ∧ ∀ z, ∃ y, T (E z) = B y := by
  obtain ⟨C,_,hc⟩ := Acceleration.Menu.right hq ht
  obtain ⟨D,_,hd⟩ := restricted he hb ht
  let M := 1-E.comp A
  refine ⟨max 1 (‖B‖*D*‖A‖+C*‖M‖),le_max_left ..,?_⟩
  filter_upwards [hc,hd,ha] with i hi hj ha
  obtain ⟨T,hT,ht⟩ := hi
  obtain ⟨W,hW,hw⟩ := hj
  obtain ⟨hh,hs⟩ := Price.split he ha hw ht
  refine ⟨(B.comp W).comp A + T.comp M,?_,hh,fun z => ⟨W z,hs z⟩⟩
  refine (norm_add_le _ _).trans (le_trans ?_ (le_max_right ..))
  refine add_le_add (((B.comp W).opNorm_comp_le A).trans ?_)
    ((T.opNorm_comp_le M).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
  exact mul_le_mul_of_nonneg_right ((B.opNorm_comp_le W).trans
    (mul_le_mul_of_nonneg_left hW (norm_nonneg _))) (norm_nonneg _)

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
