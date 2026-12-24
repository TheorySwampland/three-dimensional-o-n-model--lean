module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Bound
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Kernel

/-! Currents on oriented bonds of both signs. Every reflection normal to a
lattice direction maps oriented bonds to oriented bonds, and the current of
the image is the current read in the reflected configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState IsLocalL2 signedPermutation
  axisReflection diagonalReflection ReflectionPositive)

/-- An axis with an orientation. -/
abbrev Step : Type := Fin 3 × Bool

/-- The displacement of an oriented bond. -/
def shift (s : Step) : Site := if s.2 then Pi.single s.1 1 else -Pi.single s.1 1

/-- The image of an oriented axis under a reflection. -/
def turn (v : Dir) (s : Step) : Step :=
  if s.1 = v.1 then (v.2,!s.2) else if s.1 = v.2 then (v.1,!s.2) else s

theorem turn_turn (v : Dir) (s : Step) : turn v (turn v s) = s := by
  revert v s
  decide

theorem shift_turn (v : Dir) (s : Step) : shift (turn v s) = reflect v 0 (shift s) := by
  revert v s
  decide

theorem abs_level_shift (v : Dir) (s : Step) : |level v (shift s)| ≤ 2 := by
  revert v s
  decide

theorem reflect_add (v : Dir) (k : ℤ) (x y : Site) :
    reflect v k (x + y) = reflect v k x + reflect v 0 y := by
  rw [reflect, reflect, reflect, level_add]
  module

theorem reflect_zero (v : Dir) : reflect v 0 0 = 0 := by simp [reflect, level]

/-- The linear part of a reflection is a signed permutation of the axes. -/
theorem reflect_signed (v : Dir) : reflect v 0 =
    signedPermutation (Equiv.swap v.1 v.2) fun l => if l = v.1 ∨ l = v.2 then -1 else 1 := by
  funext x l
  obtain ⟨i,j⟩ := v
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [reflect, signedPermutation, level, vec, Equiv.swap_apply_def]

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

/-- The planes normal to the axes and to the diagonals in one notation. -/
theorem reflectionPositive_of
    (ha : ∀ (i : Fin 3) (k : ℤ),
      ReflectionPositive ν.toMeasure {x | k ≤ 2 * x i} (axisReflection i k))
    (hd : ∀ i j : Fin 3, i ≠ j → ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ∀ k : ℤ,
      ReflectionPositive ν.toMeasure {x | k ≤ x i + ε * x j} (diagonalReflection i j ε k))
    (v : Dir) (k : ℤ) : ReflectionPositive ν.toMeasure {x | k ≤ level v x} (reflect v k) := by
  obtain ⟨i,j⟩ := v
  by_cases h : i = j
  · subst h
    have h1 := ha i k
    have h2 : reflect (i,i) k = axisReflection i k := by
      funext x l
      by_cases hl : l = i
      · subst hl
        simp [reflect, axisReflection, level, vec]
        ring
      · simp [reflect, axisReflection, vec, hl]
    rw [h2]
    simpa only [level, ← two_mul] using h1
  · have h1 := hd i j h 1 (.inl rfl) k
    have h2 : reflect (i,j) k = diagonalReflection i j 1 k := by
      funext x l
      by_cases hl : l = i
      · subst hl
        simp [reflect, diagonalReflection, level, vec, h]
        ring
      · by_cases hl' : l = j
        · subst hl'
          simp [reflect, diagonalReflection, level, vec, h, hl]
          ring
        · simp [reflect, diagonalReflection, vec, h, hl, hl']
    rw [h2]
    simpa only [level, one_mul] using h1

theorem reflectionPositive (hr : IsReflectionPositiveState ν.toMeasure) (v : Dir) (k : ℤ) :
    ReflectionPositive ν.toMeasure {x | k ≤ level v x} (reflect v k) :=
  reflectionPositive_of hr.axis hr.diagonal v k

/-- A stationary state with positive reflections in all planes normal to the lattice
directions. Mixing is not required. -/
structure IsMirrored (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  stationary : IsTranslationInvariant ν
  linear : ∀ v : Dir, MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ reflect v 0)
    ν.toMeasure ν.toMeasure
  positive : ∀ (v : Dir) (k : ℤ),
    ReflectionPositive ν.toMeasure {x | k ≤ level v x} (reflect v k)

theorem isMirrored (hr : IsReflectionPositiveState ν.toMeasure) : IsMirrored ν where
  stationary := hr.stationary
  linear v := by
    rw [reflect_signed]
    exact hr.cubic _ _ fun i => by split_ifs <;> simp
  positive := reflectionPositive hr

/-- The current along an oriented bond. -/
def link (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (s : Step) (x : Site)
    (σ : SpinConfiguration N) : ℝ := β * ⟪T (σ x).val, (σ (x + shift s)).val⟫_ℝ

theorem continuous_link (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (s : Step) (x : Site) :
    Continuous (link β T s x) :=
  continuous_const.mul ((T.continuous.comp (Ward.continuous_site x)).inner (Ward.continuous_site _))

theorem link_true (i : Fin 3) (x : Site) (σ : SpinConfiguration N) :
    link β T (i,true) x σ = current β T i x σ := rfl

theorem link_false (hT : T.adjoint = -T) (i : Fin 3) (x : Site) (σ : SpinConfiguration N) :
    link β T (i,false) x σ = -current β T i (x - Pi.single i 1) σ := by
  rw [link, current, sub_add_cancel, shift, ite_eq_right (by simp), ← sub_eq_add_neg,
    Generator.skew_inner hT, real_inner_comm]
  ring

theorem link_shift (s : Step) (a x : Site) (σ : SpinConfiguration N) :
    link β T s x (fun y => σ (a + y)) = link β T s (a + x) σ := by
  simp only [link, add_assoc]

theorem link_reflect (v : Dir) (k : ℤ) (s : Step) (x : Site) (σ : SpinConfiguration N) :
    link β T (turn v s) (reflect v k x) σ = link β T s x (σ ∘ reflect v k) := by
  simp only [link, shift_turn, ← reflect_add, Function.comp_apply]

/-- A bound for the currents of the positive bonds holds for both orientations. -/
theorem link_sq_le_of {D : ℝ} (hb : ∀ (P : Finset (Site × Fin 3)) (f : Site × Fin 3 → ℝ),
      (∫ σ, (∑ x ∈ P, f x * current β T x.2 x.1 σ)^2 ∂ν.toMeasure) ≤ D * ∑ x ∈ P, f x ^ 2)
    (hT : T.adjoint = -T) (s : Step) (P : Finset Site) (f : Site → ℝ) :
    (∫ σ, (∑ x ∈ P, f x * link β T s x σ)^2 ∂ν.toMeasure) ≤ D * ∑ x ∈ P, f x ^ 2 := by
  classical
  obtain ⟨i,b⟩ := s
  cases b
  · have hi : Function.Injective fun x : Site => ((x - Pi.single i 1, i) : Site × Fin 3) :=
      fun x y h => sub_left_injective (Prod.ext_iff.mp h).1
    have h := hb (P.image fun x => (x - Pi.single i 1, i))
      fun x => f (x.1 + Pi.single i 1)
    simp only [Finset.sum_image hi.injOn, sub_add_cancel] at h
    simpa only [link_false hT, mul_neg, Finset.sum_neg_distrib, neg_sq] using h
  · have hi : Function.Injective fun x : Site => ((x, i) : Site × Fin 3) :=
      fun x y h => (Prod.ext_iff.mp h).1
    have h := hb (P.image fun x => (x, i)) fun x => f x.1
    simpa only [Finset.sum_image hi.injOn, link_true] using h

theorem integral_link_sq_le (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (s : Step)
    (P : Finset Site) (f : Site → ℝ) :
    (∫ σ, (∑ x ∈ P, f x * link β T s x σ)^2 ∂ν.toMeasure) ≤ β * ‖T‖^2 * ∑ x ∈ P, f x ^ 2 :=
  link_sq_le_of (integral_currents_sq_le hβ hν hT) hT s P f

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
