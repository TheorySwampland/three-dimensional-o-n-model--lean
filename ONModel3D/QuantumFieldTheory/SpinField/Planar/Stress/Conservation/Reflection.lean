module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Color
import Mathlib.Algebra.QuadraticDiscriminant

/-! Symmetry of the joint real reflection pairing follows from the
orthogonal covariance and permutation law of the same mixed kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Conservation

open Filter ScalarStressKernel
open scoped ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- The permutation field of the conformal structure, used before conservation. -/
def Permutes (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n l (x : Config 2 n), Function.Injective x →
    ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x

/-- Smoothness at every tuple of distinct points, without a hypothesis
on any value assigned on the diagonals. -/
def Smooth (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}

abbrev Word := PositiveWord 2 (Fin 2)

/-- Reindex also when the two lengths are written as different natural
number expressions. -/
theorem reindex (he : Permutes G) {n m : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    {x : Config 2 n} (hx : Function.Injective x) (e : Fin m ≃ Fin n) :
    G m (l ∘ e) (x ∘ e) = G n l x := by
  have h : m = n := by simpa using Fintype.card_congr e
  subst m
  exact he n l x hx e

/-- The fixed reflection in the hyperplane at time zero. -/
def frame : Tensor := QFTInfra.CFT.reflection (axis (0 : Axis 2))

theorem frame_diagonal : frame = Matrix.diagonal ![-1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, QFTInfra.CFT.reflection, radius, axis, Pi.single_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]

theorem frame_orthogonal : frame.transpose * frame = 1 := by
  exact Geometry.reflection_orthogonal (y := axis (d := 2) 0)
    (fun he => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [axis] using congrFun he 0))

theorem frame_square : frame * frame = 1 := by
  simpa only [frame_diagonal, Matrix.diagonal_transpose] using frame_orthogonal

theorem frame_twice (x : Point 2) : frame.mulVec (frame.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, frame_square, Matrix.one_mulVec]

theorem transform_twice (l : Fin 2 ⊕ Tensor) : transform frame (transform frame l) = l := by
  cases l with
  | inl i => rfl
  | inr A =>
    change Sum.inr (frame * (frame * A * frame.transpose) * frame.transpose) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, frame_square, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, frame_square, Matrix.transpose_one, Matrix.mul_one]

theorem frame_time (x : Point 2) : frame.mulVec x 0 = -x 0 := by
  rw [frame_diagonal, Matrix.mulVec_diagonal]
  simp

theorem distinct_pair (a b : Word) :
    Function.Injective (Fin.append (fun i => frame.mulVec (a.point i)) b.point) := by
  refine Fin.append_injective_iff.mpr ⟨?_, b.distinct, ?_⟩
  · exact (show Function.Involutive frame.mulVec from frame_twice).injective.comp a.distinct
  · intro i j he
    have ht := congrFun he 0
    rw [frame_time] at ht
    exact (lt_trans (neg_neg_of_pos (a.positive i)) (b.positive j)).ne ht

private theorem append_flip {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    Fin.append f g ∘ finAddFlip = Fin.append g f := by
  funext i
  cases i using Fin.addCases <;> simp

/-- At this stage only the orthogonal reflection is needed. -/
theorem pairing_comm_of_frame (he : Permutes G)
    (hf : ∀ n l (x : Config 2 n), Function.Injective x →
      G n (transform frame ∘ l) (fun i => frame.mulVec (x i)) = G n l x) (a b : Word) :
    reflectedPairing G a b = reflectedPairing G b a := by
  have hmove := hf _ (Fin.append (transform frame ∘ a.label) b.label) _ (distinct_pair a b)
  have hlabel :
      transform frame ∘ Fin.append (transform frame ∘ a.label) b.label =
        Fin.append a.label (transform frame ∘ b.label) := by
    funext i
    cases i using Fin.addCases <;> simp [transform_twice]
  have hpoint :
      (fun i => frame.mulVec
        (Fin.append (fun j => frame.mulVec (a.point j)) b.point i)) =
      Fin.append a.point (fun i => frame.mulVec (b.point i)) := by
    funext i
    cases i using Fin.addCases <;> simp [frame_square]
  rw [hlabel, hpoint] at hmove
  have hflip := reindex he (Fin.append (transform frame ∘ b.label) a.label)
    (distinct_pair b a) finAddFlip
  rw [append_flip, append_flip] at hflip
  exact hmove.symm.trans hflip

theorem pairing_comm (he : Permutes G) (hp : G.IsPrimary (fun _ => Δ)) (a b : Word) :
    reflectedPairing G a b = reflectedPairing G b a := by
  apply pairing_comm_of_frame he _ a b
  intro n l x hx
  simpa only [one_smul, add_zero, Real.one_rpow, one_mul] using
    (hp n l x hx).1 frame 0 1 frame_orthogonal one_pos

theorem gram {J : Type} [Fintype J] (hr : G.IsReflectionPositive)
    (w : J → Word) (c : J → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * reflectedPairing G (w i) (w j) := by
  let e := (Fintype.equivFin J).symm
  have he (f : J → ℝ) : (∑ i, f (e i)) = ∑ j, f j := e.sum_comp f
  rw [← he]
  refine (hr _ (w ∘ e) (c ∘ e)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact he (fun j => c (e i) * c j * reflectedPairing G (w (e i)) (w j))

variable {I : Type} [Fintype I]

def action (G : ScalarStressKernel 2 (Fin 2)) (u : I → Word) (w : Word) : ℝ :=
  ∑ i, reflectedPairing G (u i) w

def gramSum (G : ScalarStressKernel 2 (Fin 2)) (u v : I → Word) : ℝ :=
  ∑ i, ∑ j, reflectedPairing G (u i) (v j)

/-- Apply joint reflection positivity to the signed sum of the two
stress packets together with the colored spectator word. -/
theorem difference_sq_le (he : Permutes G) (hr : G.IsReflectionPositive)
    (hp : G.IsPrimary (fun _ => Δ)) (u v : I → Word) (w : Word) :
    (action G u w - action G v w) ^ 2 ≤
      (gramSum G u u - gramSum G v u - (gramSum G u v - gramSum G v v)) *
        reflectedPairing G w w := by
  have hq (t : ℝ) : 0 ≤
      (gramSum G u u - gramSum G v u - (gramSum G u v - gramSum G v v)) * (t * t) +
      2 * (action G u w - action G v w) * t + reflectedPairing G w w := by
    let W : Option (I ⊕ I) → Word := fun a => a.elim w (Sum.elim u v)
    let c : Option (I ⊕ I) → ℝ := fun a => a.elim 1 (Sum.elim (fun _ => t) (fun _ => -t))
    have h := gram hr W c
    simp only [Fintype.sum_option, Fintype.sum_sum_type, W, c, Option.elim,
      Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, neg_mul, mul_neg,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
      pairing_comm he hp w (u _), pairing_comm he hp w (v _)] at h
    unfold action gramSum
    linarith only [h]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

theorem vanishing_of_gram (he : Permutes G) (hr : G.IsReflectionPositive)
    (hp : G.IsPrimary (fun _ => Δ)) (u : ℝ → I → Word) (w : Word) {D : ℝ}
    (hD : Tendsto (fun t => (action G (u t) w - action G (u 0) w) / t)
      (𝓝[>] 0) (𝓝 D))
    (hG : Tendsto (fun t => (gramSum G (u t) (u t) - gramSum G (u 0) (u t) -
      (gramSum G (u t) (u 0) - gramSum G (u 0) (u 0))) / t ^ 2)
      (𝓝[>] 0) (𝓝 0)) : D = 0 := by
  have h := le_of_tendsto_of_tendsto (hD.pow 2) (hG.mul_const (reflectedPairing G w w))
    (Eventually.of_forall fun t => by
      simp only [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (difference_sq_le he hr hp (u t) (u 0) w) (sq_nonneg t))
  rw [zero_mul] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

end Conservation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
