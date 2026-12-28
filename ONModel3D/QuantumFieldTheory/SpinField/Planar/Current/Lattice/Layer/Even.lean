module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Growth

/-!
# The even part of a conditional mean

Let A be a conditional mean of F given spins in a set symmetric about the
plane 0. If the conditional covariance of F and its mirror image is small,
then the even part of A is close to F as seen from the near side of a plane
at a small height. Only two moment relations of A are used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Stress.Fixed Stress.Fixed.Shell
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Slide (Local lower upper pair raw)

variable {A F X : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}

/-- The average of an observable and its image in the plane 0. -/
def even (A : Observable) : Observable := fun σ => (A σ + Slide.flip 0 0 A σ) / 2

theorem flip_flip (A : Observable) : Slide.flip 0 0 (Slide.flip 0 0 A) = A := by
  funext σ
  refine congrArg A (funext fun x => congrArg σ ?_)
  change (Normal.axis 0).mirror (2 * 0) ((Normal.axis 0).mirror (2 * 0) x) = x
  rw [Normal.axis_mirror]
  unfold QFTInfra.LatticeMaximalCorrelation.axisReflection
  simp only [Function.update_idem, Function.update_self, sub_sub_cancel, Function.update_eq_self]

theorem even_flip (A : Observable) : Slide.flip 0 0 (even A) = even A := by
  funext σ
  change (Slide.flip 0 0 A σ + Slide.flip 0 0 (Slide.flip 0 0 A) σ) / 2 = _
  rw [flip_flip, add_comm]
  rfl

theorem even_bounded (hA : IsBoundedObservable A) : IsBoundedObservable (even A) := by
  have h := (hA.add (Slide.bounded_flip hA 0 0)).smul (1 / 2)
  refine (congrArg IsBoundedObservable (funext fun σ => ?_)).mp h
  change 1 / 2 * (A σ + Slide.flip 0 0 A σ) = (A σ + Slide.flip 0 0 A σ) / 2
  ring

theorem raw_flip (hr : IsReflectionPositiveState ν.toMeasure) (hA : IsBoundedObservable A)
    (hF : IsBoundedObservable F) :
    raw ν (Slide.flip 0 0 A) F = raw ν A (Slide.flip 0 0 F) := by
  have h := Construction.Transfer.invariant ((Normal.axis 0).mirror_preserving hr (2 * 0))
    ((Slide.bounded_flip hA 0 0).mul hF).1
  unfold raw
  rw [← h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact congrArg (· * Slide.flip 0 0 F σ) (congrFun (flip_flip A) σ)

theorem even_defect (hr : IsReflectionPositiveState ν.toMeasure) (hA : IsBoundedObservable A)
    (hF : IsBoundedObservable F) (h₁ : raw ν A A = raw ν A F)
    (h₂ : pair ν 0 0 F F - raw ν A (Slide.flip 0 0 F) ≤ ε) :
    (∫ σ, even A σ ^ 2 ∂ν.toMeasure) - 2 * raw ν (even A) F + pair ν 0 0 F F ≤ ε := by
  have hB := Slide.bounded_flip hA 0 0
  have i₁ := (bounded_sq hA).integrable ν
  have i₂ := (bounded_sq hB).integrable ν
  have i₃ := (hA.mul hB).integrable ν
  have e₁ : (∫ σ, even A σ ^ 2 ∂ν.toMeasure) =
      (∫ σ, A σ ^ 2 ∂ν.toMeasure) / 2 + raw ν A (Slide.flip 0 0 A) / 2 := by
    have hs : Integrable (fun σ => A σ ^ 2 / 4 + Slide.flip 0 0 A σ ^ 2 / 4) ν.toMeasure :=
      (i₁.div_const 4).add (i₂.div_const 4)
    have he : (∫ σ, even A σ ^ 2 ∂ν.toMeasure) = (∫ σ, A σ ^ 2 ∂ν.toMeasure) / 4 +
        (∫ σ, Slide.flip 0 0 A σ ^ 2 ∂ν.toMeasure) / 4 + raw ν A (Slide.flip 0 0 A) / 2 := by
      unfold raw
      rw [← integral_div, ← integral_div, ← integral_div,
        ← integral_add (i₁.div_const 4) (i₂.div_const 4), ← integral_add hs (i₃.div_const 2)]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      dsimp only [even]
      ring
    rw [he, flip_square hr hA]
    ring
  have e₂ : raw ν (even A) F = raw ν A F / 2 + raw ν A (Slide.flip 0 0 F) / 2 := by
    rw [← raw_flip hr hA hF]
    unfold raw
    rw [← integral_div, ← integral_div,
      ← integral_add (((hA.mul hF).integrable ν).div_const 2)
        (((hB.mul hF).integrable ν).div_const 2)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only [even]
    ring
  have e₃ : (∫ σ, A σ ^ 2 ∂ν.toMeasure) = raw ν A A := by simp only [raw, sq]
  have h₄ := pair_le_square hr hA 0 0
  rw [e₁, e₂]
  change raw ν A (Slide.flip 0 0 A) ≤ _ at h₄
  linarith only [h₁, h₂, h₄, e₃]

/-- Item C4 for any A with these two moment relations. -/
theorem even_distance (hr : IsReflectionPositiveState ν.toMeasure) {n D : ℕ} (hD : 0 < D)
    (hn : n ≤ D) (hF : Local (upper 0 D) F) (hA : IsBoundedObservable A)
    (hd : DependsOn A {x : Site | |x 0| ≤ n}) (h₁ : raw ν A A = raw ν A F)
    (h₂ : pair ν 0 0 F F - raw ν A (Slide.flip 0 0 F) ≤ ε)
    (hX : IsBoundedObservable X) (hx : DependsOn X (lower 0 n)) :
    (∫ σ, X σ * (F σ - even A σ) ∂ν.toMeasure) ^ 2 ≤ (∫ σ, X σ ^ 2 ∂ν.toMeasure) *
      ((n : ℝ) / D * (∫ σ, F σ ^ 2 ∂ν.toMeasure) + ε) := by
  have hq : DependsOn (even A) (lower 0 (n : ℤ)) := by
    intro σ τ he
    refine congrArg (· / 2) (congrArg₂ (· + ·) 
      (hd fun x (hx : |x 0| ≤ n) => he x (show x 0 ≤ n from (abs_le.mp hx).2)) (hd ?_))
    intro x (hx : |x 0| ≤ n)
    refine he _ ?_
    change (Normal.axis 0).mirror (2 * 0) x 0 ≤ n
    rw [Normal.axis_mirror, QFTInfra.LatticeMaximalCorrelation.axisReflection,
      Function.update_self]
    have := (abs_le.mp hx).1
    omega
  refine (distance_sq hr (hF.mono fun x (hy : (D : ℤ) ≤ x 0) =>
    show (n : ℤ) ≤ x 0 from (Nat.cast_le.mpr hn).trans hy)
    (even_bounded hA) hq hX hx).trans
    (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun σ => sq_nonneg _))
  have hg := growth_bound hr hF hn
  have he := even_defect hr hA hF.1 h₁ h₂
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hs : pair ν 0 n F F - pair ν 0 0 F F ≤ (n : ℝ) / D * ∫ σ, F σ ^ 2 ∂ν.toMeasure := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD', mul_comm]
    exact hg
  linarith only [hs, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
