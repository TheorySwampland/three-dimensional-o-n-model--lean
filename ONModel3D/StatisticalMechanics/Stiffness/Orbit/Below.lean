module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Thin
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Helmholtz

/-! Tests which vanish above a height. A smooth step cuts a test to the left side of the
plane `x 0 = 0`, and tests on opposite sides have disjoint supports. The divergence
of a test is close to the divergence of a gradient. -/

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

/-- The test vanishes above the height `c`. -/
def IsBelow (c : ℝ) (f : RealTest) : Prop := ∀ y : Point 2, c < y 0 → f y = 0

variable {c ε : ℝ} {f g : RealTest} {u : Fin 3 → RealTest}

theorem IsBelow.axisDerivative (h : IsBelow c f) (i : Fin 3) : IsBelow c (axisDerivative i f) := by
  intro y hy
  change fderiv ℝ f y (Pi.single i 1) = 0
  have h1 : ⇑f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [((continuous_apply (0 : Fin 3)).tendsto y).eventually (lt_mem_nhds hy)] with z hz
    exact h z hz
  rw [h1.fderiv_eq]
  simp

theorem IsBelow.div (h : ∀ i, IsBelow c (u i)) : IsBelow c (div u) := by
  intro y hy
  rw [Joint.div, sum_apply]
  exact Finset.sum_eq_zero fun i _ => (h i).axisDerivative i y hy

theorem isBelow_cut (hε : 0 < ε) (hg : HasCompactSupport (⇑g)) : IsBelow (-ε) (cut (below ε) g) :=
  fun y hy => by rw [cut_apply (contDiff_below ε) hg, below_zero hε hy.le, zero_mul]

theorem integral_disjoint (hc : c < 0) (hf : IsBelow c f) (hg : IsBelow c (mirrorTest g)) :
    ∫ y, f y * g y = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  rcases le_or_gt (y 0) c with h | h
  · have h1 := hg (back y) (by rw [back_zero]; linarith)
    rw [mirrorTest_apply, back_back] at h1
    simp [h1]
  · simp [hf y h]

theorem newtonPair_sub_left (f g h : RealTest) :
    newtonPair (f - g) h = newtonPair f h - newtonPair g h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, newtonPair_add_left, newtonPair_smul_left]
  ring

theorem newtonPair_add_self_le (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    newtonPair (f + g) (f + g) ≤ 2 * newtonPair f f + 2 * newtonPair g g := by
  have h := newtonPair_nonneg (f := f - g) (hf.sub hg)
  rw [newtonPair_sub_left, newtonPair_symm f, newtonPair_symm g, newtonPair_sub_left,
    newtonPair_sub_left, newtonPair_symm g f] at h
  rw [newtonPair_add_left, newtonPair_add_right, newtonPair_add_right, newtonPair_symm g f]
  linarith

theorem dot_add_self_le (u v : Fin 3 → RealTest) : dot (u + v) (u + v) ≤ 2 * dot u u + 2 * dot v v := by
  have h := dot_self_nonneg (u - v)
  simp only [Joint.dot_sub_left, Joint.dot_sub_right, Joint.dot_comm v u] at h
  simp only [Joint.dot_add_left, Joint.dot_add_right, Joint.dot_comm v u]
  linarith

theorem div_add (u v : Fin 3 → RealTest) : div (u + v) = div u + div v := divLinear.map_add u v

theorem div_sub (u v : Fin 3 → RealTest) : div (u - v) = div u - div v := divLinear.map_sub u v

theorem div_grad_add (f g : RealTest) : div (grad (f + g)) = div (grad f) + div (grad g) := by
  rw [← div_add]
  exact congrArg div (Joint.gradLinear.map_add f g)

theorem div_grad_sub (f g : RealTest) : div (grad (f - g)) = div (grad f) - div (grad g) := by
  rw [← div_sub]
  exact congrArg div (Joint.gradLinear.map_sub f g)

/-- The divergence of a test is close to the one of a gradient. -/
theorem exists_potential (hu : Compact u) (hε : 0 < ε) : ∃ (g : RealTest) (e : Fin 3 → RealTest),
    HasCompactSupport (⇑g) ∧ Compact e ∧ dot e e < ε ∧ div u = div (grad g) + div e ∧
      dot (grad g) (grad g) ≤ 2 * dot u u + 2 * ε := by
  obtain ⟨h, g, hh, hg, he⟩ := exists_curl_add_grad u hu hε
  refine ⟨g, u - curl h - grad g, hg, fun i => ((hu i).sub (Joint.compact_curl hh i)).sub
    (compact_grad hg i), he, ?_, ?_⟩
  · rw [div_sub, div_sub, Joint.div_curl]
    abel
  · have h1 := dot_add_self_le u (-(u - curl h - grad g))
    have h2 : dot (-(u - curl h - grad g)) (-(u - curl h - grad g)) =
        dot (u - curl h - grad g) (u - curl h - grad g) := by
      rw [← neg_one_smul ℝ (u - curl h - grad g), Joint.dot_smul_left, Joint.dot_smul_right]
      ring
    have h3 : u + -(u - curl h - grad g) = curl h + grad g := by abel
    rw [h2, h3, Joint.dot_add_left, Joint.dot_add_right, Joint.dot_add_right, Joint.dot_grad_curl,
      Joint.dot_comm (curl h) (grad g), Joint.dot_grad_curl] at h1
    linarith [dot_self_nonneg (curl h)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
