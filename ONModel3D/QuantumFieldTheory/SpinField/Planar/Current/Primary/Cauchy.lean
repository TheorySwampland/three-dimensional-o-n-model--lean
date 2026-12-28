module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

/-!
# Finite differences in the reflected Hilbert form

Reflection positivity bounds the pairing of a difference of words by
its own square. If the scaled square tends to zero, every derivative
obtained from the pairing vanishes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open ScalarCurrentKernel (transform dimension)
open Stress.Conservation (frame_square frame_twice frame_time frame_orthogonal)

variable {G : Mixed} {Δ : ℝ} {n m : ℕ} {I : Type} [Fintype I]

/-- The fixed reflection of Euclidean time. -/
abbrev turnTime : Frame 2 := reflection (axis (0 : Axis 2))

abbrev MixedWord : Type := SeparatedKernel.PositiveWord 2 Label

/-- The reflected pairing of two words of currents and spins. -/
def paired (G : Mixed) (a b : MixedWord) : ℝ :=
  SeparatedKernel.reflectedPairing G turnTime.mulVec (transform turnTime) a b

theorem turn_label (l : Label) : transform turnTime (transform turnTime l) = l := by
  rcases l with v | ⟨u, v⟩
  · rfl
  · change Sum.inr (u, turnTime.mulVec (turnTime.mulVec v)) = _
    exact congrArg (fun p => Sum.inr (u, p)) (frame_twice v)

theorem paired_distinct (a b : MixedWord) :
    Injective (Fin.append (turnTime.mulVec ∘ a.point) b.point) := by
  refine Fin.append_injective_iff.mpr ⟨?_, b.distinct, fun i j he => ?_⟩
  · exact (show Involutive turnTime.mulVec from frame_twice).injective.comp a.distinct
  · have ht := congrFun he 0
    rw [comp_apply] at ht
    have hf : turnTime.mulVec (a.point i) 0 = -a.point i 0 := frame_time _
    rw [hf] at ht
    exact (lt_trans (neg_neg_of_pos (a.positive i)) (b.positive j)).ne ht

theorem reindex_word (hG : IsVectorKernel G Δ) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (e : Fin m ≃ Fin n) : G m (l ∘ e) (x ∘ e) = G n l x := by
  have h : m = n := by simpa using Fintype.card_congr e
  subst m
  exact hG.primary.permutation n l x hx e

private theorem append_flip {α : Type} (f : Fin m → α) (g : Fin n → α) :
    Fin.append f g ∘ finAddFlip = Fin.append g f := by
  funext i
  cases i using Fin.addCases <;> simp

theorem paired_comm (hG : IsVectorKernel G Δ) (a b : MixedWord) : paired G a b = paired G b a := by
  let θ := transform (I := SpinVector) (A := Unit) turnTime
  have hmove := hG.primary.primary.similarity _ (Fin.append (θ ∘ a.label) b.label) _
    (paired_distinct a b) turnTime 0 1 frame_orthogonal one_pos
  have hl : θ ∘ Fin.append (θ ∘ a.label) b.label = Fin.append a.label (θ ∘ b.label) := by
    funext i
    cases i using Fin.addCases <;> simp [θ, turn_label]
  have hx : (fun i => (1 : ℝ) • turnTime.mulVec
      (Fin.append (turnTime.mulVec ∘ a.point) b.point i) + 0) =
      Fin.append a.point (turnTime.mulVec ∘ b.point) := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, comp_apply, one_smul, add_zero]
      exact frame_twice _
    | right i => simp only [Fin.append_right, comp_apply, one_smul, add_zero]
  rw [hl, hx, Real.one_rpow, one_mul] at hmove
  have hflip := reindex_word hG (Fin.append (θ ∘ b.label) a.label) (paired_distinct b a) finAddFlip
  rw [append_flip, append_flip] at hflip
  exact hmove.symm.trans hflip

theorem paired_gram (hG : IsVectorKernel G Δ) {J : Type} [Fintype J] (w : J → MixedWord)
    (c : J → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * paired G (w i) (w j) := by
  let e := (Fintype.equivFin J).symm
  have he (f : J → ℝ) : (∑ i, f (e i)) = ∑ j, f j := e.sum_comp f
  rw [← he]
  refine (hG.primary.positive _ (w ∘ e) (c ∘ e)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  exact he fun j => c (e i) * c j * paired G (w (e i)) (w j)

/-- The pairing of a sum of words with one word. -/
def total (G : Mixed) (u : I → MixedWord) (w : MixedWord) : ℝ := ∑ i, paired G (u i) w

/-- The pairing of two sums of words. -/
def cross (G : Mixed) (u v : I → MixedWord) : ℝ := ∑ i, ∑ j, paired G (u i) (v j)

theorem difference_bound (hG : IsVectorKernel G Δ) (u v : I → MixedWord) (w : MixedWord) :
    (total G u w - total G v w) ^ 2 ≤
      (cross G u u - cross G v u - (cross G u v - cross G v v)) * paired G w w := by
  have hq (t : ℝ) : 0 ≤
      (cross G u u - cross G v u - (cross G u v - cross G v v)) * (t * t) +
        2 * (total G u w - total G v w) * t + paired G w w := by
    let W : Option (I ⊕ I) → MixedWord := fun a => a.elim w (Sum.elim u v)
    let c : Option (I ⊕ I) → ℝ := fun a => a.elim 1 (Sum.elim (fun _ => t) fun _ => -t)
    have h := paired_gram hG W c
    simp only [Fintype.sum_option, Fintype.sum_sum_type, W, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, one_mul, mul_one, neg_mul, mul_neg, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib, paired_comm hG w (u _), paired_comm hG w (v _)] at h
    unfold total cross
    linarith only [h]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  linarith only [hd]

/-- A null square forces the derivative of every pairing to vanish. -/
theorem derivative_zero (hG : IsVectorKernel G Δ) (u : ℝ → I → MixedWord) (w : MixedWord) {D : ℝ}
    (hD : Tendsto (fun t => (total G (u t) w - total G (u 0) w) / t) (𝓝[>] 0) (𝓝 D))
    (hz : Tendsto (fun t => (cross G (u t) (u t) - cross G (u 0) (u t) -
      (cross G (u t) (u 0) - cross G (u 0) (u 0))) / t ^ 2) (𝓝[>] 0) (𝓝 0)) : D = 0 := by
  have h := le_of_tendsto_of_tendsto (hD.pow 2) (hz.mul_const (paired G w w))
    (.of_forall fun t => by
      simp only [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (difference_bound hG (u t) (u 0) w) (sq_nonneg t))
  rw [zero_mul] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
