module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Word

/-!
# Conformal chart and positivity with currents

The chart from the unit ball to the positive half-space acts on current
polarizations by a reflection. Time reflection positivity gives the
Cauchy–Schwarz inequality between a finite combination of spin words
and any mixed word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction Stress
open Critical.Interaction hiding radius
open Stress.Geometry Matrix SeparatedKernel
open Stress.Conservation (frame frame_twice frame_time frame_orthogonal frame_square)
open Stress.Insertion.Radial (axisTime chart chart_injective chart_positive chart_mirror shift_ne)
open scoped ContDiff

variable {G : Mixed} {Δ : ℝ} {n m : ℕ} {x : Config 2 n}

abbrev MixedWord : Type := PositiveWord 2 Label

/-- The reflected pairing with polar vectors. -/
def mirrored (G : Mixed) (a b : MixedWord) : ℝ :=
  G.reflectedPairing frame.mulVec (ScalarCurrentKernel.transform frame) a b

theorem transform_twice (l : Label) :
    ScalarCurrentKernel.transform frame (ScalarCurrentKernel.transform frame l) = l := by
  rcases l with v | ⟨u, v⟩
  · rfl
  · change Sum.inr (u, frame.mulVec (frame.mulVec v)) = _
    rw [frame_twice]

theorem mirrored_distinct (a b : MixedWord) :
    Function.Injective (Fin.append (frame.mulVec ∘ a.point) b.point) := by
  refine Fin.append_injective_iff.mpr ⟨?_, b.distinct, ?_⟩
  · exact (show Function.Involutive frame.mulVec from frame_twice).injective.comp a.distinct
  · intro i j he
    have ht := congrFun he 0
    rw [Function.comp_apply, frame_time] at ht
    exact (lt_trans (neg_neg_of_pos (a.positive i)) (b.positive j)).ne ht

private theorem append_flip {α : Type} (f : Fin m → α) (g : Fin n → α) :
    Fin.append f g ∘ finAddFlip = Fin.append g f := by
  funext i
  cases i using Fin.addCases <;> simp

/-- Reindexing between two expressions for the same length. -/
theorem reindex_mixed (hp : ∀ n l (x : Config 2 n), Function.Injective x →
      ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x)
    (l : Fin n → Label) (hx : Function.Injective x) (e : Fin m ≃ Fin n) :
    G m (l ∘ e) (x ∘ e) = G n l x := by
  have h : m = n := by simpa using Fintype.card_congr e
  subst m
  exact hp n l x hx e

theorem mirrored_comm (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (a b : MixedWord) :
    mirrored G a b = mirrored G b a := by
  let θ := ScalarCurrentKernel.transform (I := SpinVector) (A := Unit) frame
  have hmove := hc.correlations.primary.similarity _ (Fin.append (θ ∘ a.label) b.label) _
    (mirrored_distinct a b) frame 0 1 frame_orthogonal one_pos
  have hl : θ ∘ Fin.append (θ ∘ a.label) b.label = Fin.append a.label (θ ∘ b.label) := by
    funext i
    cases i using Fin.addCases <;> simp [θ, transform_twice]
  have hx : (fun i => (1 : ℝ) • frame.mulVec
      (Fin.append (frame.mulVec ∘ a.point) b.point i) + 0) =
      Fin.append a.point (frame.mulVec ∘ b.point) := by
    funext i
    cases i using Fin.addCases <;> simp [frame_square]
  rw [hl, hx, Real.one_rpow, one_mul] at hmove
  have hflip := reindex_mixed hc.correlations.permutation (Fin.append (θ ∘ b.label) a.label)
    (mirrored_distinct b a) finAddFlip
  rw [append_flip, append_flip] at hflip
  exact hmove.symm.trans hflip

/-- Cauchy–Schwarz for one word against a finite combination. -/
theorem mirrored_sq_le (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) {ι : Type}
    [Fintype ι] (a : ι → MixedWord) (c : ι → ℝ) (b : MixedWord) :
    (∑ i, c i * mirrored G (a i) b) ^ 2 ≤
      (∑ i, ∑ j, c i * c j * mirrored G (a i) (a j)) * mirrored G b b := by
  let e := Fintype.equivFin ι
  have hq (t : ℝ) : 0 ≤ mirrored G b b * (t * t) +
      2 * (∑ i, c i * mirrored G (a i) b) * t +
      ∑ i, ∑ j, c i * c j * mirrored G (a i) (a j) := by
    have hp := hc.correlations.positive (Fintype.card ι + 1)
      (Fin.cons b (a ∘ e.symm)) (Fin.cons t (c ∘ e.symm))
    change 0 ≤ ∑ i, ∑ j, _ * _ * mirrored G _ _ at hp
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply] at hp
    have h₁ : (∑ i : Fin (Fintype.card ι), t * c (e.symm i) * mirrored G b (a (e.symm i))) =
        t * ∑ i, c i * mirrored G (a i) b := by
      rw [e.symm.sum_comp fun i => t * c i * mirrored G b (a i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mirrored_comm hc b]; ring
    have h₂ : (∑ i : Fin (Fintype.card ι), (c (e.symm i) * t * mirrored G (a (e.symm i)) b +
        ∑ j : Fin (Fintype.card ι), c (e.symm i) * c (e.symm j) *
          mirrored G (a (e.symm i)) (a (e.symm j)))) =
        t * (∑ i, c i * mirrored G (a i) b) +
          ∑ i, ∑ j, c i * c j * mirrored G (a i) (a j) := by
      rw [Finset.sum_add_distrib, e.symm.sum_comp fun i => c i * t * mirrored G (a i) b,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [e.symm.sum_comp fun i => ∑ j : Fin (Fintype.card ι), c i * c (e.symm j) *
          mirrored G (a i) (a (e.symm j))]
        exact Finset.sum_congr rfl fun i _ =>
          e.symm.sum_comp fun j => c i * c j * mirrored G (a i) (a j)
    rw [h₁, h₂] at hp
    refine hp.trans_eq ?_
    ring
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith only [hd]

/-- The chart multiplies a mixed word by one factor at each insertion. -/
theorem chart_word (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (l : Fin n → Label)
    (hx : Function.Injective x) (hn : ∀ i, x i + axisTime ≠ 0) :
    G n (fun i => ScalarCurrentKernel.transform (QFTInfra.CFT.reflection (x i + axisTime)) (l i))
        (chart ∘ x) =
      (∏ i, radius (x i + axisTime) ^
        (2 * ScalarCurrentKernel.dimension (d := 2) (fun _ => Δ) (l i))) * G n l x := by
  have ht {k : ℕ} (l : Fin k → Label) {y : Config 2 k} (hy : Function.Injective y)
      (b : Point 2) : G k l (fun i => y i + b) = G k l y := by
    have h := hc.correlations.primary.similarity k l y hy 1 b 1 (by simp) one_pos
    have hl : ScalarCurrentKernel.transform (I := SpinVector) (A := Unit) (1 : Frame 2) ∘ l = l := by
      funext i
      rw [Function.comp_apply]
      rcases l i with v | ⟨u, v⟩ <;> simp [ScalarCurrentKernel.transform]
    simpa only [hl, one_mulVec, one_smul, Real.one_rpow, one_mul] using h
  have hi : Function.Injective fun i => x i + axisTime := fun _ _ h => hx (add_right_cancel h)
  have h := hc.correlations.primary.inversion n l _ hi hn
  rw [ht l hx] at h
  refine Eq.trans ?_ h
  exact ht _ (Stress.Insertion.Radial.inv_injective.comp hi) (-((1 / 2 : ℝ) • axisTime))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
