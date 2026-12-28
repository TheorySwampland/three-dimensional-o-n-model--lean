module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant

/-!
# A current next to one spin is bounded on magnetic words

Send the current, the central spin and the exterior word through the
chart. Cauchy–Schwarz separates the magnetic norm of the exterior
combination from the square of the inner pair, which stays bounded on
the sphere of radius one half.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction Stress
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory
open Stress.Geometry Matrix SeparatedKernel Stress.Insertion
open Stress.Conservation (frame)
open Stress.Insertion.Radial (Word axisTime chart chart_injective chart_positive chart_mirror
  shift_ne shift_sq append_two)
open scoped ContDiff RealInnerProductSpace

variable {G : Mixed} {K : Kernel 2} {Δ : ℝ} {n m : ℕ} {u : Point 2} {a : Fin 2} {i j : Fin 3}

/-- One current against spins, as a vector word. -/
def flowWord (G : Mixed) : VectorWord := fun n l i u x =>
  G (n + 1) (Fin.cons (vector i) (spin ∘ l)) (Fin.cons u x)

theorem radius_zero : radius (0 : Point 2) = 0 := by simp [radius]

theorem half_ne (hu : radius u = 1 / 2) : u ≠ 0 := by
  rintro rfl
  rw [radius_zero] at hu
  norm_num at hu

/-- The spin word in the half-space. -/
def spinWord (b : Word) : MixedWord where
  length := b.length
  label := spin ∘ b.label
  point := chart ∘ b.point
  distinct := chart_injective.comp b.distinct
  positive k := chart_positive (b.inside k)

/-- The current with a coordinate polarization and the central spin. -/
def innerWord (a : Fin 2) (j : Fin 3) (hu : radius u = 1 / 2) : MixedWord where
  length := 2
  label := ![vector j, spin a]
  point := ![chart u, chart 0]
  distinct := injective_two (chart_injective.ne (half_ne hu))
  positive k := by
    fin_cases k
    · exact chart_positive (by rw [hu]; norm_num)
    · exact chart_positive (by rw [radius_zero]; norm_num)

private theorem append_pair {α : Type} (f : Fin n → α) (p q : α) :
    Fin.append f ![p, q] = Fin.cons p (Fin.cons q f) ∘
      (finAddFlip.trans (finCongr (Nat.add_comm 2 n))) := by
  have h : Fin.append f ![p, q] = Fin.append ![p, q] f ∘ finAddFlip := by
    funext k
    cases k using Fin.addCases <;> simp
  rw [h, append_two]
  rfl

private theorem outer_joint (b : Word) (hu : radius u = 1 / 2) :
    Function.Injective (Fin.append b.outer ![u, 0]) := by
  refine Fin.append_injective_iff.mpr ⟨b.outer_distinct, injective_two (half_ne hu), ?_⟩
  intro k d he
  have h := b.outside k
  rw [he] at h
  fin_cases d
  · change 1 < radius u at h
    rw [hu] at h
    norm_num at h
  · change 1 < radius (0 : Point 2) at h
    rw [radius_zero] at h
    norm_num at h

private theorem outer_pole (b : Word) (hu : radius u = 1 / 2) (k : Fin (b.length + 2)) :
    Fin.append b.outer ![u, 0] k + axisTime ≠ 0 := by
  cases k using Fin.addCases with
  | left k =>
    rw [Fin.append_left]
    exact shift_ne (b.outside k).ne'
  | right k =>
    rw [Fin.append_right]
    fin_cases k
    · exact shift_ne (show radius u ≠ 1 by rw [hu]; norm_num)
    · exact shift_ne (show radius (0 : Point 2) ≠ 1 by rw [radius_zero]; norm_num)

private theorem slot_update (l : Fin n → Label) (v : Point 2) (b : Label) :
    Fin.append l ![.inr ((), v), b] =
      Function.update (Fin.append l ![.inr ((), 0), b]) (Fin.natAdd n 0) (.inr ((), v)) := by
  funext k
  cases k using Fin.addCases with
  | left k =>
    rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left, Fin.append_left]
  | right k =>
    fin_cases k
    · simp
    · rw [Function.update_of_ne (by simp [Fin.ext_iff]), Fin.append_right, Fin.append_right]
      rfl

/-- One exterior reading in the half-space. -/
theorem exterior_chart (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (a : Fin 2)
    (i : Fin 3) (hu : radius u = 1 / 2) (b : Word) :
    (b.poleScale Δ)⁻¹ * ∑ j, (QFTInfra.CFT.reflection (u + axisTime)).mulVec (axis i) j *
        mirrored G (spinWord b) (innerWord a j hu) =
      radius (u + axisTime) ^ 4 * exterior (flowWord G) Δ a i u b := by
  let R := QFTInfra.CFT.reflection (u + axisTime)
  let X : Config 2 (b.length + 2) := Fin.append b.outer ![u, 0]
  have hX : Function.Injective X := outer_joint b hu
  have hch : chart ∘ X = Fin.append (frame.mulVec ∘ chart ∘ b.point) ![chart u, chart 0] := by
    funext k
    cases k using Fin.addCases with
    | left k =>
      simp only [X, Function.comp_apply, Fin.append_left]
      exact chart_mirror (b.nonzero k) (b.inside k)
    | right k =>
      simp only [X, Function.comp_apply, Fin.append_right]
      fin_cases k <;> rfl
  have hinj : Function.Injective (chart ∘ X) := chart_injective.comp hX
  have hsum : (∑ j, R.mulVec (axis i) j * mirrored G (spinWord b) (innerWord a j hu)) =
      G (b.length + 2) (Fin.append (spin ∘ b.label) ![.inr ((), R.mulVec (axis i)), spin a])
        (chart ∘ X) := by
    have hm (j : Fin 3) : mirrored G (spinWord b) (innerWord a j hu) =
        G (b.length + 2) (Fin.append (spin ∘ b.label) ![.inr ((), axis j), spin a])
          (chart ∘ X) := by
      rw [hch]
      rfl
    have hl := (hc.conserved (b.length + 2)
      (Fin.append (spin ∘ b.label) ![.inr ((), 0), spin a]) _ hinj (Fin.natAdd b.length 0) ()).1
    simp only [Function.update_eq_self, ← slot_update] at hl
    have hv : R.mulVec (axis i) = ∑ j, R.mulVec (axis i) j • (axis j : Point 2) := by
      funext k
      simp [axis, Finset.sum_apply, Pi.single_apply]
    simp only [hm]
    conv_rhs => rw [hv]
    let F := IsLinearMap.mk' _ hl
    change _ = F (∑ j, R.mulVec (axis i) j • (axis j : Point 2))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (F.map_smul _ _).symm
  have hw := chart_word hc (Fin.append (spin ∘ b.label) ![vector i, spin a]) hX (outer_pole b hu)
  have hlab : (fun k => ScalarCurrentKernel.transform
      (QFTInfra.CFT.reflection (X k + axisTime))
        (Fin.append (spin ∘ b.label) ![vector i, spin a] k)) =
      Fin.append (spin ∘ b.label) ![.inr ((), R.mulVec (axis i)), spin a] := by
    funext k
    cases k using Fin.addCases with
    | left k => simp only [Fin.append_left]; rfl
    | right k =>
      simp only [X, Fin.append_right]
      fin_cases k <;> rfl
  have hfac : (∏ k, radius (X k + axisTime) ^ (2 * ScalarCurrentKernel.dimension (d := 2)
      (I := SpinVector) (A := Unit) (fun _ => Δ)
        (Fin.append (spin ∘ b.label) ![vector i, spin a] k))) =
      b.poleScale Δ / b.scale Δ * radius (u + axisTime) ^ 4 := by
    rw [Fin.prod_univ_add, ← b.poleScale_outer Δ, Fin.prod_univ_two]
    simp only [X, Fin.append_left, Fin.append_right]
    change (∏ k, radius (b.outer k + axisTime) ^ (2 * Δ)) *
      (radius (u + axisTime) ^ (2 * ((2 : ℕ) : ℝ)) * radius (0 + axisTime) ^ (2 * Δ)) = _
    rw [zero_add, Stress.Insertion.Radial.radius_axisTime, Real.one_rpow, mul_one,
      show (2 : ℝ) * ((2 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hre : G (b.length + 2) (Fin.append (spin ∘ b.label) ![vector i, spin a]) X =
      flowWord G (b.length + 1) (Fin.cons a b.label) i u (Fin.cons 0 b.outer) := by
    have hX' : Function.Injective (Fin.cons u (Fin.cons 0 b.outer) : Config 2 (b.length + 2)) := by
      have h := hX
      simp only [X] at h
      rw [append_pair] at h
      exact h.of_comp_right (Equiv.surjective _)
    have h := reindex_mixed hc.correlations.permutation
      (Fin.cons (vector i) (Fin.cons (spin a) (spin ∘ b.label))) hX'
      (finAddFlip.trans (finCongr (Nat.add_comm 2 b.length)))
    rw [← append_pair, ← append_pair] at h
    refine h.trans ?_
    unfold flowWord
    rw [Fin.comp_cons]
  rw [hlab, hfac, hre] at hw
  rw [hsum, hw, exterior]
  have h₁ := (b.poleScale_pos Δ).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
