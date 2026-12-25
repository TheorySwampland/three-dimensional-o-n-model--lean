module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Torus

/-! The two blocks of a finite graph under positive one-site tilts,
discovery/front.md and positive/active.md. At fixed radii the blocks are
independent. The mean of a bond of the first block increases with the radii of
this block, and that of a bond of the second block decreases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open PhaseDiagram
open MeasureTheory hiding average
open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical.AxialComparison
open scoped unitInterval

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {V E : Type} [Fintype V] [Fintype E]
  (S : Graph V E) (P Q : Sector) {u : V → I}

theorem conditional_scale {H H' : (V → Coords) → ℝ} {r : ℝ}
    (h : ∀ a b, H' (sample P Q u a b) = r * H (sample P Q u a b)) :
    S.conditional P Q H' u = r * S.conditional P Q H u := by
  simp only [Graph.conditional, average, h, mul_assoc, integral_const_mul, mul_div_assoc]

theorem conditional_product {F G : (V → Coords) → ℝ} {f : (V → P.Ω) → ℝ} {g : (V → Q.Ω) → ℝ}
    (hf : ∀ a b, F (sample P Q u a b) = f a) (hg : ∀ a b, G (sample P Q u a b) = g b) :
    S.conditional P Q (F * G) u = S.conditional P Q F u * S.conditional P Q G u := by
  have hp := (P.good S.x S.y S.hJ S.hh).partition.pos u
  have hq := (Q.good S.x S.y S.hK S.hg).partition.pos (otherBlock u)
  have h1 (r : ℝ) : average Q.μ Q.dir S.x S.y S.K S.g (fun _ => r) (otherBlock u) = r := by
    rw [average, integral_const_mul]
    exact mul_div_cancel_right₀ _ hq.ne'
  have h2 (r : ℝ) : average P.μ P.dir S.x S.y S.J S.h (fun _ => r) u = r := by
    rw [average, integral_const_mul]
    exact mul_div_cancel_right₀ _ hp.ne'
  have h3 (r : ℝ) : average Q.μ Q.dir S.x S.y S.K S.g (fun b => r * g b) (otherBlock u) =
      r * average Q.μ Q.dir S.x S.y S.K S.g g (otherBlock u) := by
    simp only [average, mul_assoc, integral_const_mul, mul_div_assoc]
  have h4 (r : ℝ) : average P.μ P.dir S.x S.y S.J S.h (fun a => f a * r) u =
      average P.μ P.dir S.x S.y S.J S.h f u * r := by
    simp only [average, mul_right_comm _ r, integral_mul_const, div_mul_eq_mul_div]
  simp only [Graph.conditional, Pi.mul_apply, hf, hg, h1, h2, h3, h4]

theorem conditional_left_eq (x y : V) (u : V → I) :
    S.conditional P Q (left x y) u =
      radius u x * radius u y * average P.μ P.dir S.x S.y S.J S.h (edge P.dir x y) u := by
  have := S.conditional_left P Q u (H := left x y) (r := 0) (.edge x y) fun a b => by
    rw [left_sample, zero_add]
  rwa [zero_add] at this

theorem conditional_right_eq (x y : V) (u : V → I) :
    S.conditional P Q (right x y) u = radius (otherBlock u) x * radius (otherBlock u) y *
      average Q.μ Q.dir S.x S.y S.K S.g (edge Q.dir x y) (otherBlock u) := by
  have := S.conditional_right P Q u (H := right x y) (r := 0) (.edge x y) fun a b => by
    rw [right_sample, zero_add]
  rwa [zero_add] at this

theorem monotone_left (x y : V) : Monotone (S.conditional P Q (left x y)) := by
  have hp := P.good S.x S.y S.hJ S.hh
  intro u v huv
  rw [conditional_left_eq, conditional_left_eq]
  exact mul_le_mul (monotone_radius_pair x y huv) (hp.mono (.edge x y) huv)
    (hp.mem (.edge x y) u).1 (radius_pair_mem x y v).1

theorem monotone_right (x y : V) : Monotone (S.conditional P Q (-right x y)) := by
  have hq := Q.good S.x S.y S.hK S.hg
  intro u v huv
  have he (u : V → I) : S.conditional P Q (-right x y) u = -1 * S.conditional P Q (right x y) u :=
    conditional_scale S P Q fun a b => (neg_one_mul _).symm
  have hv := antitone_otherBlock huv
  rw [he, he, conditional_right_eq, conditional_right_eq, neg_one_mul, neg_one_mul, neg_le_neg_iff]
  exact mul_le_mul (monotone_radius_pair x y hv) (hq.mono (.edge x y) hv)
    (hq.mem (.edge x y) _).1 (radius_pair_mem x y _).1

variable {S} {D : Split A i j} {ν : Measure (V → Spin N)} {c : ℝ}

/-- Positive one-site tilts keep the correlation of two increasing conditional means. -/
theorem tilted (h : Density D S ν 1 c) {J : Type} [Fintype J] (v : J → V) {w : J → ℝ → ℝ}
    (hw : ∀ a, Continuous (w a)) (hp : ∀ a, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < w a t)
    {F G : (V → Coords) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hf : Monotone (S.conditional D.P D.Q F)) (hg : Monotone (S.conditional D.P D.Q G))
    (hfg : ∀ u, S.conditional D.P D.Q F u * S.conditional D.P D.Q G u ≤
      S.conditional D.P D.Q (F * G) u) :
    Positive ν (fun η => ∏ a, w a (proj A (η (v a)) (η (v a))))
      (fun η => F (D.coord ∘ η)) (fun η => G (D.coord ∘ η)) := by
  let W (z : V → Coords) := ∏ a, w a (left (v a) (v a) z)
  have hW : Continuous W := continuous_finsetProd _ fun a _ => (hw a).comp (continuous_left _ _)
  have ht (H : (V → Coords) → ℝ) (hH : Continuous H) :
      (∫ η, (∏ a, w a (proj A (η (v a)) (η (v a)))) * H (D.coord ∘ η) ∂ν) =
        ∫ u, S.conditional D.P D.Q H u * (c * S.mass D.P D.Q u * ∏ a, w a (u (v a)).val)
          ∂Measure.pi fun _ => D.prior := by
    have h1 := h.integral_conditional (H := fun z => W z * H z) (hW.mul hH)
    simp only [Pi.one_apply, one_mul] at h1
    refine (Eq.trans (integral_congr_ae (.of_forall fun η => ?_)) h1).trans
      (integral_congr_ae (.of_forall fun u => ?_))
    · simp only [W, left, Function.comp_apply, D.left]
    · have h2 := conditional_scale S D.P D.Q (u := u) (H := H) (H' := fun z => W z * H z)
        (r := ∏ a, w a (u (v a)).val) fun a b => by simp only [W, left_diagonal]
      beta_reduce
      rw [h2]
      ring
  refine positive_of_mixture D.prior
    (blockPartition_mul_weights (S.scale_partition D.P D.Q h.pos) v (fun a t => w a t.val)
      (fun a => (hw a).comp continuous_subtypeVal) fun a t => hp a _ t.property)
    (S.continuous_conditional _ _ hF) (S.continuous_conditional _ _ hG)
    (S.continuous_conditional _ _ (hF.mul hG)) hf hg hfg ?_ (ht F hF) (ht G hG) (ht _ (hF.mul hG))
  simpa only [mul_one, Graph.conditional_const, one_mul] using ht (fun _ => 1) continuous_const

/-- The bonds of the two blocks, with the sign of the second one reversed. -/
theorem tilted_blocks (h : Density D S ν 1 c) {J : Type} [Fintype J] (v : J → V) {w : J → ℝ → ℝ}
    (hw : ∀ a, Continuous (w a)) (hp : ∀ a, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < w a t) (x y x' y' : V) :
    Positive ν (fun η => ∏ a, w a (proj A (η (v a)) (η (v a))))
      (fun η => proj A (η x) (η y)) (fun η => -proj Aᶜ (η x') (η y')) := by
  have := tilted h v hw hp (continuous_left x y) (continuous_right x' y').neg
    (monotone_left S _ _ x y) (monotone_right S _ _ x' y') fun u =>
      (conditional_product S D.P D.Q (F := left x y) (G := -right x' y') (left_sample _ _ u · · x y)
        fun a b => by rw [Pi.neg_apply, right_sample]).ge
  simpa only [left, right, Pi.neg_apply, Function.comp_apply, D.left, D.right] using this

/-- A function of the radii is constant at fixed radii. -/
theorem tilted_amplitude (h : Density D S ν 1 c) {J : Type} [Fintype J] (v : J → V)
    {w : J → ℝ → ℝ} (hw : ∀ a, Continuous (w a)) (hp : ∀ a, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < w a t)
    {F : (V → Coords) → ℝ} (hF : Continuous F) (hf : Monotone (S.conditional D.P D.Q F)) (z : V) :
    Positive ν (fun η => ∏ a, w a (proj A (η (v a)) (η (v a))))
      (fun η => F (D.coord ∘ η)) (fun η => proj A (η z) (η z)) := by
  have hz (u : V → I) : S.conditional D.P D.Q (left z z) u = (u z).val := by
    have := conditional_scale S D.P D.Q (u := u) (H := fun _ => 1) (H' := left z z)
      (r := (u z).val) fun a b => by rw [left_diagonal, mul_one]
    rwa [S.conditional_const, mul_one] at this
  have := tilted h v hw hp hF (continuous_left z z) hf (monotone_left S _ _ z z) fun u => by
    rw [hz, conditional_scale S D.P D.Q (u := u) (H := F) (H' := F * left z z) (r := (u z).val)
      fun a b => by rw [Pi.mul_apply, left_diagonal, mul_comm], mul_comm]
  simpa only [left, Function.comp_apply, D.left] using this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
