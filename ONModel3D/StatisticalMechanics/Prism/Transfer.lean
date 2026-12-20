module

public import ONModel3D.StatisticalMechanics.FiniteVolume

/-! An end vector and a positive symmetric transfer kernel relative to a
probability measure, as in ising-ii/center.md, lines 3–7, and prism/bridge.md,
lines 3–17. The exponent on the transfer counts bonds between rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

structure Transfer (X : Type) [TopologicalSpace X] [MeasurableSpace X] where
  ρ : Measure X
  prob : IsProbabilityMeasure ρ
  b : C(X,ℝ)
  T : C(X,C(X,ℝ))
  b_pos : ∀ x, 0 < b x
  T_pos : ∀ x y, 0 < T x y
  symm : ∀ x y, T x y = T y x
  psd : ∀ f : C(X,ℝ), 0 ≤ ∫ x, f x * (∫ y, T x y * f y ∂ρ) ∂ρ

attribute [instance] Transfer.prob

namespace Transfer

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X] in
theorem continuous_link : Continuous fun p : X × X => A.T p.1 p.2 :=
  (A.T.continuous.comp continuous_fst).eval continuous_snd

def evolve (f : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => ∫ y, A.T x y * f y ∂A.ρ, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := A.ρ)
        (f := fun x y => A.T x y * f y)
        (A.continuous_link.mul (f.continuous.comp continuous_snd)) isCompact_univ⟩

theorem evolve_apply (f : C(X,ℝ)) (x : X) :
    A.evolve f x = ∫ y, A.T x y * f y ∂A.ρ := rfl

def state : ℕ → C(X,ℝ)
  | 0 => A.b
  | n+1 => A.evolve (state n)

theorem state_zero : A.state 0 = A.b := by rw [state]

theorem state_succ (n : ℕ) : A.state (n+1) = A.evolve (A.state n) := by rw [state]

theorem state_succ_apply (n : ℕ) (x : X) :
    A.state (n+1) x = ∫ y, A.T x y * A.state n y ∂A.ρ := by rw [state_succ,evolve_apply]

omit [SecondCountableTopology X] [T2Space X] in
theorem positive_integral {f : X → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂A.ρ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [Set.eq_univ_of_forall (s := Function.support f) (fun x => (hp x).ne'),measure_univ]
  exact zero_lt_one

theorem state_pos (n : ℕ) (x : X) : 0 < A.state n x := by
  induction n generalizing x with
  | zero => rw [state_zero]; exact A.b_pos x
  | succ n ih =>
    rw [state_succ_apply]
    exact A.positive_integral ((A.T x).continuous.mul (A.state n).continuous)
      fun y => mul_pos (A.T_pos x y) (ih y)

def pairing (f g : C(X,ℝ)) : ℝ := ∫ x, f x * g x ∂A.ρ

omit [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X] in
theorem pairing_symm (f g : C(X,ℝ)) : A.pairing f g = A.pairing g f := by
  simp only [pairing,mul_comm]

theorem evolve_symm (f g : C(X,ℝ)) :
    A.pairing f (A.evolve g) = A.pairing (A.evolve f) g := by
  have hc : Continuous (fun p : X × X => f p.1 * (A.T p.1 p.2 * g p.2)) :=
    (f.continuous.comp continuous_fst).mul (A.continuous_link.mul
      (g.continuous.comp continuous_snd))
  unfold pairing
  simp only [evolve_apply,← integral_const_mul,← integral_mul_const]
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  rw [A.symm x y]
  ac_rfl

def partition (n : ℕ) : ℝ := A.pairing A.b (A.state n)

def pressure (n : ℕ) : ℝ := Real.log (A.partition n)

theorem partition_pos (n : ℕ) : 0 < A.partition n :=
  A.positive_integral (A.b.continuous.mul (A.state n).continuous)
    fun x => mul_pos (A.b_pos x) (A.state_pos n x)

theorem state_pairing (i j : ℕ) :
    A.pairing (A.state i) (A.state j) = A.partition (i+j) := by
  induction i generalizing j with
  | zero => rw [state_zero,zero_add]; rfl
  | succ i ih =>
    rw [state_succ,← evolve_symm,← state_succ,ih,show i.succ+j=i+(j+1) by omega]

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
