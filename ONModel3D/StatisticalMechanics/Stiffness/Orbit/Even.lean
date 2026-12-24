module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Below

/-! The current of a vector test on the left side of the plane `x 0 = 0` has nearly the
same prediction as the gradient of an even test, cut at the plane,
continuity/orbit-score.md, section 4, before (13). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact grad dot div divLinear curl compact_div compact_grad newtonPair_div_grad
  newtonPair_nonneg newtonPair_sq_le newtonPair_div_le dot_self_nonneg exists_curl_add_grad)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair newtonPair_symm newtonPair_add_left
  newtonPair_add_right newtonPair_smul_left newtonPair_smul_right)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ContDiff Topology

variable {ε : ℝ} {u : Fin 3 → RealTest}

/-- The current of a test on the left side has nearly the same prediction as the
gradient of an even test, cut at the plane. -/
theorem exists_even_potential (hu : Compact u) (hε : 0 < ε) : ∃ g : RealTest,
    HasCompactSupport (⇑g) ∧ mirrorTest g = g ∧
      dot (grad g) (grad g) ≤ 8 * dot u u + 2 * ε ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      newtonPair (div (u - cutField (below r) (grad g)))
        (mirrorTest (div (u - cutField (below r) (grad g)))) ≤ ε := by
  obtain ⟨g₀, e, hg₀, he, hed, hfe, hgb⟩ := exists_potential hu (show 0 < ε / 4 by positivity)
  let g := g₀ + mirrorTest g₀
  have hg : HasCompactSupport (⇑g) := hg₀.add (compact_mirrorTest hg₀)
  have hgm : mirrorTest g = g := by
    simp only [g, map_add, mirrorTest_mirrorTest, add_comm]
  have hgd : dot (grad g) (grad g) ≤ 8 * dot u u + 2 * ε := by
    have h1 := dot_add_self_le (grad g₀) (mirrorField (grad g₀))
    rw [dot_mirrorField, ← grad_mirrorTest] at h1
    have h2 : grad g = grad g₀ + grad (mirrorTest g₀) := Joint.gradLinear.map_add _ _
    rw [h2]
    linarith
  refine ⟨g, hg, hgm, hgd, ?_⟩
  filter_upwards [(tendsto_dot_strip (compact_grad hg)).eventually (gt_mem_nhds hε)] with r hr
  let v := u - cutField (below r) (grad g)
  let s := cutField (strip r) (grad g)
  have hv : Compact v := fun i => (hu i).sub (compact_cut _ (compact_grad hg i))
  have hs : Compact s := compact_cutField _ (compact_grad hg)
  have h1 : cutField (below r) (grad g) + mirrorField (cutField (below r) (grad g)) = grad g - s := by
    funext i
    ext y
    have h2 : turnSign i * grad g i (back y) = grad g i y := by
      have h3 := congrArg (fun w => w i y) (grad_mirrorTest g)
      rw [hgm] at h3
      exact h3.symm
    change cut (below r) (grad g i) y + turnSign i * cut (below r) (grad g i) (back y) =
      grad g i y - cut (strip r) (grad g i) y
    rw [cut_apply (contDiff_below r) (compact_grad hg i), cut_apply (contDiff_below r)
      (compact_grad hg i), cut_apply (contDiff_strip r) (compact_grad hg i), back_zero, strip]
    linear_combination below r (-y 0) * h2
  let w := e + mirrorField e + s
  have h2 : div v + mirrorTest (div v) = div w := by
    have h3 : div (v + mirrorField v) = div (u + mirrorField u) - div (grad g - s) := by
      rw [← div_sub, ← h1, mirrorField_sub]
      congr 1
      simp only [v]
      abel
    have h4 : div (u + mirrorField u) = div (grad g) + div e + div (mirrorField e) := by
      rw [div_add, div_mirrorField, hfe, map_add, ← div_mirrorField, ← div_mirrorField,
        ← grad_mirrorTest, div_grad_add]
      abel
    rw [← div_mirrorField, ← div_add, h3, h4, div_sub, div_add, div_add]
    abel
  have hw : Compact w := fun i => ((he i).add (compact_mirrorField he i)).add (hs i)
  have h5 : newtonPair (div w) (div w) ≤ 4 * ε := by
    have n1 := dot_add_self_le (e + mirrorField e) s
    have n2 := dot_add_self_le e (mirrorField e)
    rw [dot_mirrorField] at n2
    have n3 : dot s s < ε := hr
    have n4 := newtonPair_div_le hw
    change dot w w ≤ _ at n1
    linarith
  have h6 := newtonPair_nonneg (f := div v - mirrorTest (div v))
    ((compact_div hv).sub (compact_mirrorTest (compact_div hv)))
  have h7 (p q : RealTest) : newtonPair p q = newtonPair q p := newtonPair_symm p q
  rw [newtonPair_sub_left, h7 _ (_ - _), h7 _ (_ - _), newtonPair_sub_left, newtonPair_sub_left,
    h7 (mirrorTest (div v)) (div v)] at h6
  rw [← h2, newtonPair_add_left, newtonPair_add_right, newtonPair_add_right,
    h7 (mirrorTest (div v)) (div v)] at h5
  change newtonPair (div v) (mirrorTest (div v)) ≤ ε
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
