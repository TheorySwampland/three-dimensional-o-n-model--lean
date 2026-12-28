module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Variation

/-! A unit rotation exchanges the two real components with one sign. Summing
over all components transfers it from the spin labels to the magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C : ℝ} {G : Mixed} {n : ℕ}
  {f : Fin n → SpinTest 2}

/-- The other real component. -/
def flip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

/-- Its sign in the variation of a spin label. -/
def turn (a : Fin 2) : ℝ := if a = 0 then -1 else 1

theorem flip_flip (a : Fin 2) : flip (flip a) = a := by fin_cases a <;> rfl

theorem turn_flip (a : Fin 2) : turn (flip a) = -turn a := by
  fin_cases a <;> norm_num [turn, flip]

/-- Exchange one component of a word. -/
def exchange (k : Fin n) (l : Fin n → Fin 2) : Fin n → Fin 2 :=
  Function.update l k (flip (l k))

theorem exchange_twice (k : Fin n) (l : Fin n → Fin 2) : exchange k (exchange k l) = l := by
  funext j
  by_cases h : j = k
  · subst h
    simp only [exchange, Function.update_self, flip_flip]
  · simp only [exchange, Function.update_of_ne h]

/-- The variation of a spin is the opposite component with the prescribed sign. -/
theorem charge_eq (hk : IsCurrentKernel K Δ C G) (l : Fin n → Fin 2) (x : Config 2 n)
    (hx : Function.Injective x) (k : Fin n) :
    G n (Function.update (Current.spin ∘ l) k (vary ((Current.spin ∘ l) k))) x =
      turn (l k) * K n (exchange k l) x := by
  have hl := hk.linear n (Current.spin ∘ l) x hx k
  have hv : vary ((Current.spin ∘ l) k) =
      .inl (turn (l k) • (Pi.single (flip (l k)) 1 : SpinVector)) := by
    simp only [Function.comp_apply, Current.spin, vary]
    congr 1
    generalize l k = a
    funext j
    fin_cases a <;> fin_cases j <;> simp [turn, flip]
  have hu : Function.update (Current.spin ∘ l) k
      (.inl (Pi.single (flip (l k)) 1 : SpinVector)) = Current.spin ∘ exchange k l := by
    rw [exchange, Function.comp_update]
    rfl
  rw [hv]
  have h := hl.map_smul (turn (l k)) (Pi.single (flip (l k)) 1 : SpinVector)
  refine h.trans ?_
  rw [hu, hk.magnetic n _ x hx, smul_eq_mul]

private theorem generator_zero (w : SpinSpace 2) : generator w (0 : Fin 2) = -w (1 : Fin 2) := by
  change w (0 : Fin 2) * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 -
    w (1 : Fin 2) * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = _
  simp

private theorem generator_one (w : SpinSpace 2) : generator w (1 : Fin 2) = w (0 : Fin 2) := by
  change w (0 : Fin 2) * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 -
    w (1 : Fin 2) * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = _
  simp

theorem variation_flip (ξ : RealTest) (g : SpinTest 2) (x : Point 2) (a : Fin 2) :
    variation ξ g x (flip a) = turn a * ξ x * g x a := by
  rw [Lattice.Contact.variation_apply]
  change -(ξ x * generator (g x) (flip a)) = turn a * ξ x * g x a
  fin_cases a
  · change -(ξ x * generator (g x) (1 : Fin 2)) = -1 * ξ x * g x (0 : Fin 2)
    rw [generator_one]
    ring
  · change -(ξ x * generator (g x) (0 : Fin 2)) = 1 * ξ x * g x (1 : Fin 2)
    rw [generator_zero]
    ring

/-- Transfer the rotation from all labels to all tests at fixed positions. -/
theorem charge_tests (hk : IsCurrentKernel K Δ C G) (ξ : RealTest) (f : Fin n → SpinTest 2)
    (x : Config 2 n) (hx : Function.Injective x) :
    (∑ l : Fin n → Fin 2, (∑ k, G n (Function.update (Current.spin ∘ l) k
      (vary ((Current.spin ∘ l) k))) x * ξ (x k)) * tests f l x) =
      ∑ k, ∑ l : Fin n → Fin 2, K n l x *
        tests (Function.update f k (variation ξ (f k))) l x := by
  simp only [Finset.sum_mul, charge_eq hk _ x hx]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    ⟨exchange k, exchange k, exchange_twice k, exchange_twice k⟩
  rw [← e.sum_comp fun l => K n l x * tests (Function.update f k (variation ξ (f k))) l x]
  refine Finset.sum_congr rfl fun l _ => ?_
  change _ = K n (exchange k l) x * tests (Function.update f k (variation ξ (f k)))
    (exchange k l) x
  have hp : tests (Function.update f k (variation ξ (f k))) (exchange k l) x =
      turn (l k) * ξ (x k) * tests f l x := by
    unfold tests
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [exchange, Function.update_self, variation_flip]
    rw [← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hp]
  ring

/-- Mixed moments of arbitrary compact vector tests in the kernel components. -/
theorem moment_tests (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    (∀ l : Fin n → Fin 2, Integrable fun x => K n l x * tests f l x) ∧
      mixedMoment μ f = ∑ l : Fin n → Fin 2, ∫ x, K n l x * tests f l x := by
  have hc (l : Fin n → Fin 2) := h.moments n l (fun k => projectTest (N := 2) (l k) (f k))
    fun k => Stress.WardFlux.compact_color l hf k
  refine ⟨fun l => (hc l).1, ?_⟩
  have hm := Stress.wardMoments_of_limit h.convergence
  rw [OrderedPhase.Flat.mixedMoment_component (N := 2) (μ := μ) (fun _ _ => hm _ _) f]
  exact Finset.sum_congr rfl fun l _ => (hc l).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
