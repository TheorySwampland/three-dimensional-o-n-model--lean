module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedPlan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan

/-! Linearity in the coefficients at each level of the rooted table.
The three integrations are justified separately, with respect to
report noise, the original state and the plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology


variable {I : Type} [Fintype I] {ν : Grid.Law} {M : ℝ}
    {w v : Weight I} {T : Grid.Table I}

theorem chain_congr (hw : ∀ n ≤ 3, ∀ i, Grid.Included T M n i → ∀ b, w n i b = v n i b)
    (ν : Grid.Law) (y : I × Fin 2 → ℝ) (n : ℕ) (hn : n ≤ 3) :
    chain ν M w T y n = chain ν M v T y n := by
  classical
  unfold chain
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Grid.Included T M n i
  · simp only [hi, ite_true, hw n hn i hi]
  · simp only [hi, ite_false]

theorem chain_add (ν : Grid.Law) (M : ℝ) (w v : Weight I) (T : Grid.Table I)
    (y : I × Fin 2 → ℝ) (n : ℕ) :
    chain ν M (w + v) T y n = chain ν M w T y n + chain ν M v T y n := by
  classical
  rw [chain, chain, chain, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  split <;> simp [add_mul, Finset.sum_add_distrib]

theorem chain_smul (ν : Grid.Law) (M : ℝ) (w : Weight I) (T : Grid.Table I)
    (y : I × Fin 2 → ℝ) (n : ℕ) (d : ℝ) :
    chain ν M (d • w) T y n = d * chain ν M w T y n := by
  classical
  rw [chain, chain, mul_left_comm d]
  conv_rhs => rw [Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  split <;> simp [mul_assoc, Finset.mul_sum]

theorem strain_add (ν : Grid.Law) (M : ℝ) (w v : Weight I) (T : Grid.Table I)
    (y : I × Fin 2 → ℝ) :
    strain ν M (w + v) T y = strain ν M w T y + strain ν M v T y := by
  simp only [strain, chain_add]
  ring

theorem root_smul (ν : Grid.Law) (M : ℝ) (w : Weight I) (T : Grid.Table I) (d : ℝ) :
    root ν M (d • w) T = d • root ν M w T := by
  funext σ
  simp only [root, strain, chain_smul, ← mul_add, integral_const_mul, Pi.smul_apply, smul_eq_mul]

theorem root_congr (hw : ∀ n ≤ 3, ∀ i, Grid.Included T M n i → ∀ b, w n i b = v n i b)
    (ν : Grid.Law) : root ν M w T = root ν M v T := by
  funext σ
  simp only [root, strain, chain_congr hw ν _ 2 (by decide), chain_congr hw ν _ 3 le_rfl]

/-- Integrability at the successively conditioned levels. -/
structure WeightIntegrable (P : Grid.Plan) (ν : Grid.Law) (M : ℝ)
    (W : P.Ω → Weight P.I) : Prop where
  noise : ∀ t σ, Integrable
    (fun ξ => strain ν M (W t) (P.data t) (Grid.report (P.data t) σ ξ)) (Grid.noise P.I)
  state : ∀ t, Integrable (root ν M (W t) (P.data t)) ν.toMeasure
  plan : ∀ σ, Integrable (fun t => Grid.centered ν (root ν M (W t) (P.data t)) σ) P.law.toMeasure

variable {P : Grid.Plan} {a B D L : ℝ} {r : ℕ} {W V : P.Ω → Weight P.I}

theorem weight_integrable (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hw : ∀ t, Bounded (P.data t) M L (W t))
    (hm : ∀ n i b, Measurable fun t => W t n i b) : WeightIntegrable P ν M W :=
  ⟨fun t => integrable_strain (hp.regular t) ha hB hM hL (hw t),
    fun t => root_integrable (hp.regular t) ha hB hM hL (hw t) (Or.inl rfl),
    integrable_centered_plan P.law hp.measurable hp.regular hp.bounded ha hB hM hL hw hm⟩

theorem WeightIntegrable.add_root (hw : WeightIntegrable P ν M W)
    (hv : WeightIntegrable P ν M V) (t : P.Ω) :
    root ν M ((W + V) t) (P.data t) =
      root ν M (W t) (P.data t) + root ν M (V t) (P.data t) := by
  funext σ
  simp only [root, Pi.add_apply, strain_add]
  exact integral_add (hw.noise t σ) (hv.noise t σ)

theorem WeightIntegrable.add_centered (hw : WeightIntegrable P ν M W)
    (hv : WeightIntegrable P ν M V) (t : P.Ω) (σ : SpinConfiguration 2) :
    Grid.centered ν (root ν M ((W + V) t) (P.data t)) σ =
      Grid.centered ν (root ν M (W t) (P.data t)) σ +
        Grid.centered ν (root ν M (V t) (P.data t)) σ := by
  rw [hw.add_root hv]
  simp only [Grid.centered, Pi.add_apply, integral_add (hw.state t) (hv.state t)]
  ring

theorem WeightIntegrable.add (hw : WeightIntegrable P ν M W)
    (hv : WeightIntegrable P ν M V) : WeightIntegrable P ν M (W + V) := by
  constructor
  · intro t σ
    simp only [Pi.add_apply, strain_add]
    exact (hw.noise t σ).add (hv.noise t σ)
  · intro t
    rw [hw.add_root hv]
    exact (hw.state t).add (hv.state t)
  · intro σ
    simp only [hw.add_centered hv]
    exact (hw.plan σ).add (hv.plan σ)

theorem raw_add (hw : WeightIntegrable P ν M W)
    (hv : WeightIntegrable P ν M V) (ℓ K : ℝ) :
    raw ν ℓ M K P.law P.data (W+V) =
      raw ν ℓ M K P.law P.data W + raw ν ℓ M K P.law P.data V := by
  funext σ
  unfold raw
  simp only [hw.add_centered hv, integral_add (hw.plan σ) (hv.plan σ)]
  rw [mul_add]
  rfl

theorem raw_smul (ν : Grid.Law) (ℓ M K : ℝ) (P : Grid.Plan)
    (W : P.Ω → Weight P.I) (d : ℝ) :
    raw ν ℓ M K P.law P.data (d • W) = d • raw ν ℓ M K P.law P.data W := by
  funext σ
  simp only [raw, Pi.smul_apply, root_smul, Grid.centered, smul_eq_mul, integral_const_mul,
    ← mul_sub]
  exact mul_left_comm _ _ _

theorem raw_congr (ν : Grid.Law) (ℓ K : ℝ)
    (hw : ∀ t n, n ≤ 3 → ∀ i, Grid.Included (P.data t) M n i →
      ∀ b, W t n i b = V t n i b) :
    raw ν ℓ M K P.law P.data W = raw ν ℓ M K P.law P.data V := by
  funext σ
  unfold raw
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun t =>
    congrArg (fun X => Grid.centered ν X σ) (root_congr (hw t) ν)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
