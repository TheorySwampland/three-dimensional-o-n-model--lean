module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
public import MaximalCorrelation.Definition

/-! All signed coordinate permutations preserve dyadic torus laws.
The full measure symmetry passes to any local weak limit and gives
the two-point symmetries used in the reflected slab estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def HasCubicSymmetry (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ signedPermutation π ε)
      ν.toMeasure ν.toMeasure

section Reindex

variable (k : ℕ) (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ)

/-- Reduce a signed coordinate permutation modulo the dyadic side length. -/
def dyadicReindex (hε : ∀ i, ε i = 1 ∨ ε i = -1) : DyadicTorus k ≃+ DyadicTorus k where
  toFun x i := ε i * x (π i)
  invFun x i := ε (π.symm i) * x (π.symm i)
  map_add' x y := by ext i; simp [mul_add]
  left_inv x := by
    funext i
    rcases hε (π.symm i) with h | h <;> simp [h]
  right_inv x := by
    funext i
    rcases hε i with h | h <;> simp [h]

theorem project_signedPermutation (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Site) :
    dyadicProjection k (signedPermutation π ε x) =
      dyadicReindex k π ε hε (dyadicProjection k x) := by
  funext i
  simp [dyadicProjection, signedPermutation, dyadicReindex]

theorem preservesBonds_dyadic (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    PreservesBonds (dyadicProjection k) (dyadicReindex k π ε hε) π.symm := by
  intro i
  rw [dyadicProjection_step, dyadicProjection_step]
  have he (j : Fin 3) : π j = i ↔ j = π.symm i := (Equiv.eq_symm_apply π).symm
  rcases hε (π.symm i) with h | h
  · left
    funext j
    by_cases hj : j = π.symm i <;> simp [dyadicReindex, he, hj, h]
  · right
    funext j
    by_cases hj : j = π.symm i <;> simp [dyadicReindex, he, hj, h]

end Reindex

theorem continuous_cubic (N : ℕ+) (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) :
    Continuous fun σ : SpinConfiguration N => σ ∘ signedPermutation π ε :=
  continuous_pi fun x => continuous_apply (signedPermutation π ε x)

theorem cubic_torus (N : ℕ+) (β : ℝ) (k : ℕ) :
    HasCubicSymmetry (torusState N β (dyadicProjection k)) := by
  intro π ε hε
  let R (σ : SpinConfiguration N) := σ ∘ signedPermutation π ε
  let e := dyadicReindex k π ε hε
  let p := dyadicProjection k
  have hr : Continuous R := continuous_cubic N π ε
  have hR (η : PeriodicConfig N (DyadicTorus k)) :
      R (extendPeriod p η) = extendPeriod p (fun x => η (0 + e x)) := by
    funext x
    exact congrArg η ((project_signedPermutation k π ε hε x).trans (zero_add _).symm)
  have hm : (torusState N β p).map R = torusState N β p := by
    apply ext_of_observe
    intro S F
    rw [ProbabilityMeasure.toMeasure_map, integral_map hr.measurable.aemeasurable
      (observe F).continuous.aestronglyMeasurable]
    have hc : Continuous fun σ => observe F (R σ) := (observe F).continuous.comp hr
    rw [torusState, integral_periodLaw _ _ hc, integral_periodLaw _ _ (observe F).continuous]
    simp only [hR]
    exact integral_torusLaw_affine p e π.symm (preservesBonds_dyadic k π ε hε)
      0 β (fun η => observe F (extendPeriod p η))
  exact ⟨hr.measurable,congrArg ProbabilityMeasure.toMeasure hm⟩

theorem cubic_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {ρ : ι → ProbabilityMeasure (SpinConfiguration N)}
    (hu : Tendsto ρ l (𝓝 ν)) (h : ∀ᶠ j in l, HasCubicSymmetry (ρ j)) :
    HasCubicSymmetry ν := by
  intro π ε hε
  have hc := continuous_cubic N π ε
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hu hc
  have he := tendsto_nhds_unique_of_eventuallyEq hm hu (by
    filter_upwards [h] with j hj
    exact ProbabilityMeasure.toMeasure_injective (hj π ε hε).map_eq)
  exact ⟨hc.measurable,congrArg ProbabilityMeasure.toMeasure he⟩

theorem HasCubicSymmetry.twoPoint (h : HasCubicSymmetry ν) : HasCubicTwoPoint ν := by
  have he (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
      (x : Site) : spinTwoPoint ν (signedPermutation π ε x) = spinTwoPoint ν x := by
    have h0 : signedPermutation π ε 0 = 0 := by ext; simp [signedPermutation]
    have hm := h π ε hε
    have hi := integral_map hm.aemeasurable (continuous_spin_inner N 0 x).aestronglyMeasurable
    rw [hm.map_eq] at hi
    simpa only [spinTwoPoint, Function.comp_apply, h0] using hi.symm
  constructor
  · intro x i
    have hswap : signedPermutation (Equiv.swap 0 i) (fun _ => 1) x =
        fun j => x (Equiv.swap 0 i j) := funext fun _ => one_mul _
    rw [← hswap]
    exact he (Equiv.swap 0 i) (fun _ => 1) (fun _ => Or.inl rfl) x
  · intro x i
    let ε (j : Fin 3) : ℤ := if j = i then -1 else 1
    have hε (j) : ε j = 1 ∨ ε j = -1 := by unfold ε; split <;> simp
    have hflip : signedPermutation (Equiv.refl _) ε x = Function.update x i (-x i) := by
      funext j
      by_cases hj : j = i <;> simp [signedPermutation, ε, hj]
    rw [← hflip]
    exact he _ ε hε x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
