module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LatticeCorrelation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.Data.Pi.Interval

/-!
# Lattice words at fixed distinct points

A family of lattice words determines its limit at distinct points. The
same limit is found if finitely many lattice steps are added to the
sites, since every forward difference has a finite limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {I : Type*}
  {F : LatticeObservable I} {G H : SeparatedKernel 2 I ℝ} {n : ℕ}

/-- Convergence at one configuration, with any list of differences. -/
theorem difference_tendsto (h : HasLatticeCorrelations ν F G) (l : Fin n → I)
    {x : Config 2 n} (hx : Function.Injective x) (D : List (Fin n × Fin 3)) :
    Tendsto (fun a : Spacing => forwardDifferences (d := 2) a.val D
      (latticeCorrelation ν F a l) (cell a ∘ x)) atBot (𝓝 (partialDerivatives D (G n l) x)) :=
  (h n l D {x} isCompact_singleton (by rintro _ rfl; exact hx)).tendsto_at
    (Set.mem_singleton x)

theorem word_tendsto (h : HasLatticeCorrelations ν F G) (l : Fin n → I)
    {x : Config 2 n} (hx : Function.Injective x) :
    Tendsto (fun a : Spacing => latticeCorrelation ν F a l (cell a ∘ x)) atBot
      (𝓝 (G n l x)) :=
  difference_tendsto h l hx []

/-- The lattice observables determine the kernel at distinct points. -/
theorem kernel_unique (h : HasLatticeCorrelations ν F G) (h' : HasLatticeCorrelations ν F H)
    (l : Fin n → I) {x : Config 2 n} (hx : Function.Injective x) : G n l x = H n l x :=
  tendsto_nhds_unique (word_tendsto h l hx) (word_tendsto h' l hx)

/-- One lattice step in the direction p. -/
def step (p : Fin n × Fin 3) : Fin n → Site := Pi.single p.1 (Pi.single p.2 1)

/-- A fixed number of positive lattice steps does not change the limit. -/
theorem shift_tendsto (h : HasLatticeCorrelations ν F G) (l : Fin n → I)
    {x : Config 2 n} (hx : Function.Injective x) (v : Fin n → Site) (hv : ∀ i j, 0 ≤ v i j)
    (D : List (Fin n × Fin 3)) :
    Tendsto (fun a : Spacing => forwardDifferences (d := 2) a.val D
      (latticeCorrelation ν F a l) (cell a ∘ x + v)) atBot
      (𝓝 (partialDerivatives D (G n l) x)) := by
  let P (v : Fin n → Site) : Prop := ∀ D : List (Fin n × Fin 3),
    Tendsto (fun a : Spacing => forwardDifferences (d := 2) a.val D
      (latticeCorrelation ν F a l) (cell a ∘ x + v)) atBot
      (𝓝 (partialDerivatives D (G n l) x))
  have h₀ : P 0 := fun D => by
    simp only [add_zero]
    exact difference_tendsto h l hx D
  have h₁ (v : Fin n → Site) (p : Fin n × Fin 3) (hP : P v) : P (v + step p) := fun D => by
    have ht := (hP D).add (Scaling.tendsto_spacing_zero.mul (hP (p :: D)))
    rw [zero_mul, add_zero] at ht
    refine ht.congr fun a => ?_
    have ha : a.val ≠ 0 := a.property.ne'
    change forwardDifferences (d := 2) a.val D _ (cell a ∘ x + v) + a.val *
      ((forwardDifferences (d := 2) a.val D _ (cell a ∘ x + v + step p) -
        forwardDifferences (d := 2) a.val D _ (cell a ∘ x + v)) / a.val) = _
    rw [mul_div_cancel₀ _ ha, add_sub_cancel, add_assoc]
  have h₂ (v : Fin n → Site) (p : Fin n × Fin 3) (hP : P v) (k : ℕ) : P (v + k • step p) := by
    induction k with
    | zero => rwa [zero_smul, add_zero]
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      exact h₁ _ p ih
  have h₃ (T : Finset (Fin n × Fin 3)) (k : Fin n × Fin 3 → ℕ) : P (∑ p ∈ T, k p • step p) := by
    induction T using Finset.induction_on with
    | empty => exact h₀
    | insert p T hp ih =>
      rw [Finset.sum_insert hp, add_comm]
      exact h₂ _ p ih _
  have he : v = ∑ p, (v p.1 p.2).toNat • step p := by
    funext i j
    rw [Finset.sum_apply, Finset.sum_apply, Fintype.sum_eq_single (i, j)]
    · simp [step, Int.toNat_of_nonneg (hv i j)]
    · rintro ⟨i', j'⟩ hp
      by_cases hi : i' = i
      · subst hi
        have hj : j ≠ j' := fun e => hp (by rw [e])
        simp [step, hj]
      · simp [step, Pi.single_eq_of_ne (Ne.symm hi)]
  rw [he]
  exact h₃ _ _ D

/-- The steps may depend on the spacing as long as they are bounded. -/
theorem offset_tendsto (h : HasLatticeCorrelations ν F G) (l : Fin n → I)
    {x : Config 2 n} (hx : Function.Injective x) (R : ℤ) (v : Spacing → Fin n → Site)
    (hv : ∀ a i j, 0 ≤ v a i j ∧ v a i j ≤ R) :
    Tendsto (fun a : Spacing => latticeCorrelation ν F a l (cell a ∘ x + v a)) atBot
      (𝓝 (G n l x)) := by
  intro s hs
  have hf := Set.finite_Icc (0 : Fin n → Site) fun _ _ => R
  have ha : ∀ᶠ a : Spacing in atBot, ∀ w ∈ Set.Icc (0 : Fin n → Site) (fun _ _ => R),
      latticeCorrelation ν F a l (cell a ∘ x + w) ∈ s :=
    (eventually_all_finite hf).mpr fun w hw =>
      (shift_tendsto h l hx w (fun i j => hw.1 i j) []).eventually hs
  exact ha.mono fun a h => h (v a) ⟨fun i j => (hv a i j).1, fun i j => (hv a i j).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
