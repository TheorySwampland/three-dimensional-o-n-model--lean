module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LocalReflection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Axis

/-! Shift the basic reflection inequalities to all planes of the same
parity. The half-space includes the fixed sites whenever there are any. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation
  (ReflectionPositive axisReflection diagonalReflection signedPermutation)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {H G : Set Site} {θ ψ : Site → Site}

theorem ContinuousReflection.transfer (h : ContinuousReflection ν H θ) (e : Site → Site)
    (he : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ e) ν.toMeasure ν.toMeasure)
    (hhalf : Set.MapsTo e G H) (hconj : ∀ x, θ (e x) = e (ψ x)) :
    ContinuousReflection ν G ψ := by
  intro A hA hG F hc hd
  have hr : Continuous fun σ : SpinConfiguration N => σ ∘ ψ :=
    continuous_pi fun x => continuous_apply (ψ x)
  have ht : Continuous fun σ : SpinConfiguration N => F σ * F (σ ∘ ψ) :=
    hc.mul (hc.comp hr)
  have hi := integral_map he.aemeasurable ht.aestronglyMeasurable
  rw [he.map_eq] at hi
  rw [hi]
  have heq (σ : SpinConfiguration N) : (σ ∘ e) ∘ ψ = (σ ∘ θ) ∘ e :=
    funext fun x => congrArg σ (hconj x).symm
  simp only [heq]
  apply h (e '' A) (hA.image e) (Set.image_subset_iff.mpr (fun _ hx => hhalf (hG hx)))
    (fun σ => F (σ ∘ e)) (hc.comp (continuous_pi fun x => continuous_apply (e x)))
  intro σ τ hx
  exact hd (fun i hi => hx (e i) ⟨i,hi,rfl⟩)

theorem HasCubicSymmetry.axis (hc : HasCubicSymmetry ν) (ht : IsTranslationInvariant ν)
    (i : Fin 3) (k : ℤ) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ axisReflection i k)
      ν.toMeasure ν.toMeasure := by
  let d : Site := Pi.single i k
  have he (x : Site) : axisReflection i k x =
      d + signedPermutation (Equiv.refl _) (axisSign i) x := by
    funext j
    by_cases h : j = i <;> simp [axisReflection,d,signedPermutation,axisSign,h,sub_eq_add_neg]
  have h := (hc (Equiv.refl _) (axisSign i) (axisSign_unit i)).comp (ht d)
  rw [show axisReflection i k = _ from funext he]
  exact h

theorem HasCubicSymmetry.diagonal (hc : HasCubicSymmetry ν) (ht : IsTranslationInvariant ν)
    (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (k : ℤ) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ diagonalReflection i j ε k)
      ν.toMeasure ν.toMeasure := by
  let d : Site := fun l => if l = i then k else if l = j then ε*k else 0
  let s (l : Fin 3) := if l = i ∨ l = j then -ε else 1
  have hs (l) : s l = 1 ∨ s l = -1 := by
    rcases hε with rfl | rfl <;> unfold s <;> split <;> simp
  have he (x : Site) : diagonalReflection i j ε k x =
      d + signedPermutation (Equiv.swap i j) s x := by
    funext l
    by_cases h : l = i
    · subst l
      simp [diagonalReflection,d,s,signedPermutation,sub_eq_add_neg]
    by_cases h' : l = j
    · subst l
      simp [diagonalReflection,d,s,signedPermutation,hij.symm,mul_add,sub_eq_add_neg]
    · simp [diagonalReflection,d,s,signedPermutation,h,h',Equiv.swap_apply_of_ne_of_ne h h']
  have h := (hc (Equiv.swap i j) s hs).comp (ht d)
  rw [show diagonalReflection i j ε k = _ from funext he]
  exact h

theorem axis_all_offsets (ht : IsTranslationInvariant ν) (hc : HasCubicSymmetry ν)
    (i : Fin 3)
    (hs : ContinuousReflection ν {x | 0 ≤ x i} (axisReflection i 0))
    (hb : ContinuousReflection ν {x | 0 ≤ x i} (axisReflection i (-1)))
    (k : ℤ) : ReflectionPositive ν.toMeasure {x | k ≤ 2 * x i} (axisReflection i k) := by
  let d : Site := Pi.single i (-((k+1)/2))
  have hd : d i = -((k+1)/2) := Pi.single_eq_same _ _
  have h : ContinuousReflection ν {x | 0 ≤ x i} (axisReflection i (k + 2*d i)) := by
    rcases show k + 2*d i = 0 ∨ k + 2*d i = -1 from by omega with h | h
    · rwa [h]
    · rwa [h]
  apply ContinuousReflection.reflectionPositive _ (hc.axis ht i k)
  apply h.transfer (fun x => d + x) (ht d)
  · intro x hx
    change k ≤ 2 * x i at hx
    change 0 ≤ d i + x i
    omega
  · intro x
    funext j
    by_cases hj : j = i <;> simp [axisReflection,hj]
    omega

theorem diagonal_all_offsets (ht : IsTranslationInvariant ν) (hc : HasCubicSymmetry ν)
    (i j : Fin 3) (hij : i ≠ j) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (h : ContinuousReflection ν {x | 0 ≤ x i + ε * x j} (diagonalReflection i j ε 0))
    (k : ℤ) : ReflectionPositive ν.toMeasure {x | k ≤ x i + ε * x j}
      (diagonalReflection i j ε k) := by
  let d : Site := Pi.single i (-k)
  apply ContinuousReflection.reflectionPositive _ (hc.diagonal ht i j hij ε hε k)
  apply h.transfer (fun x => d + x) (ht d)
  · intro x hx
    change k ≤ x i + ε * x j at hx
    change 0 ≤ (d + x) i + ε * (d + x) j
    simp only [Pi.add_apply, d, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_add]
    omega
  · intro x
    funext l
    by_cases hi : l = i
    · subst l
      simp [diagonalReflection,d,hij.symm,sub_eq_add_neg]
    by_cases hj : l = j
    · subst l
      simp [diagonalReflection,d,hij.symm,sub_eq_add_neg,add_comm]
    · simp [diagonalReflection,hi,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
