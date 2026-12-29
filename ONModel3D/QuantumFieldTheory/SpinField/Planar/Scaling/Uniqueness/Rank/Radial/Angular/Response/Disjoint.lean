module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Disjoint.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Disjoint.Gap

/-! A square-integrable kernel and a square-integrable remainder
depending on disjoint coordinates multiply in the same square class.
No pointwise measurability assumptions are needed for the factors. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response


open MeasureTheory Filter
open QFTInfra.Foundation
open scoped Topology


open Coordinates

theorem disjoint {I : Type} [Fintype I] (μ : Measure (Point 2)) [IsFiniteMeasure μ]
    {i j : I} (hne : i ≠ j) {f : Point 2 × Point 2 → ℝ} {g : (I → Point 2) → ℝ}
    (hf : MemLp f 2 (μ.prod μ)) (hg : MemLp g 2 (Measure.pi fun _ : I => μ))
    (hd : ∀ u v, (∀ k, k ≠ i → k ≠ j → u k = v k) → g u = g v) :
    MemLp (fun z => f (z i,z j) * g z) 2 (Measure.pi fun _ : I => μ) := by
  classical
  let ρ := Measure.pi (fun _ : Others hne => μ)
  let e := partition hne
  have hp := split_preserving μ hne
  have hr : MeasurePreserving e.symm ((μ.prod μ).prod ρ) (Measure.pi fun _ : I => μ) := hp.symm _
  by_cases hz : μ.prod μ = 0
  · have he := hr.map_eq
    rw [hz,Measure.zero_prod,Measure.map_zero] at he
    rw [← he]
    exact memLp_measure_zero
  let : NeZero (μ.prod μ) := ⟨hz⟩
  let G := g ∘ e.symm
  have hm : MemLp G 2 ((μ.prod μ).prod ρ) := hg.comp_measurePreserving hr
  obtain ⟨w,hw⟩ := hm.integrable_sq.prod_right_ae.exists
  have heq (z : I → Point 2) : g z = G (w,(e z).2) := by
    apply hd
    intro k hki hkj
    let l : Others hne := ⟨⟨k,hki⟩,fun h => hkj (congrArg Subtype.val h)⟩
    have hh := congrArg (fun p => p.2 l) (e.apply_symm_apply (w,(e z).2))
    exact hh.symm
  have ha : AEStronglyMeasurable (fun p => f p.1 * G p) ((μ.prod μ).prod ρ) :=
    hf.aestronglyMeasurable.comp_fst.mul hm.aestronglyMeasurable
  have hu : MemLp (fun p => f p.1 * G p) 2 ((μ.prod μ).prod ρ) := by
    refine (memLp_two_iff_integrable_sq ha).mpr ((hf.integrable_sq.mul_prod hw).congr
      (.of_forall fun p => ?_))
    have hv : G p = G (w,p.2) := by
      simpa only [G,Function.comp_apply,e.apply_symm_apply] using heq (e.symm p)
    simp only [mul_pow,hv]
  refine (hu.comp_measurePreserving hp).ae_eq (.of_forall fun z => ?_)
  change f (partition hne z).1 * g (e.symm (e z)) = _
  rw [split_pair,e.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
