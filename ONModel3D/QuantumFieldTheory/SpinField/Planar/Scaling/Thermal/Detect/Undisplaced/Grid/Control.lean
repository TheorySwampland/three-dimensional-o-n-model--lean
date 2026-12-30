module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
import UniqueCFT.Analysis.HarmonicProfile

/-! Observables controlled in a row and in its free cubes, and regular tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Grid

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable (β) in
/-- The law generating the signal may differ from the law in its score. -/
def Input (ν : Law) (r : ℕ) (μ : Law) : Prop :=
  μ = ν ∨ ∃ k, r ≤ k ∧ μ = freeCube β k

variable (β) in
/-- Uniform quadratic control before averaging over the cubic group. -/
structure Controlled (ν : Law) (r : ℕ) (B : ℝ) (X : Observable) : Prop where
  nonneg : 0 ≤ B
  bounded : IsBoundedObservable X
  support : DependsOn X (box r : Set Site)
  moment : ∀ μ, Input β ν r μ → (∫ σ, (X σ) ^ 2 ∂μ.toMeasure) ≤ B ^ 2

variable {ν μ : Law} {r : ℕ} {B C : ℝ} {X Y : Observable}

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I : Type} [Fintype I] {T : Table I} {ν : Law} {r : ℕ} {M a B : ℝ}

variable (β) in
/-- All input laws use the same signals and the same score function.
The velocity is integrated only against the original prior. -/
structure Regular (ν : Law) (r : ℕ) (a B : ℝ) (T : Table I) : Prop where
  center : T.pos T.root = 0
  support : ∀ u, DependsOn (T.signal u) (box r : Set Site)
  signal : ∀ μ, Input β ν r μ → ∀ u, Posterior.Controlled μ a B (T.signal u)
  velocity : ∀ i b j, Posterior.Controlled ν a B (T.velocity i b j)

/-- The triangular cutoff is tested only on the positions before any
differentiation. -/
private theorem chain_bound (hT : Regular β ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (c : Part) (y : I × Fin 2 → ℝ) (n : ℕ) (hn : n ≤ 3) :
    |chain ν M c T y n| ≤
      dimension I ^ 3 * (6 ^ 3 * ((4096 * M ^ 3) *
        (Posterior.mixedCost a B * Posterior.size y ^ 3))) := by
  classical
  have hC := Posterior.mixedCost_pos ha hB
  have hy := Posterior.size_pos y
  have hD := dimension_pos I
  let L := (4096 * M ^ 3) * (Posterior.mixedCost a B * Posterior.size y ^ 3)
  have hL : 0 ≤ L := by unfold L; positivity
  have hsum (i : Fin n → I) :
      |if Included T M n i then
        ∑ b : Fin n → Posterior.Axis, Chain.weight n (polarization c) (T.pos ∘ i) b *
          Posterior.mixed ν T.signal T.velocity y n i b
      else 0| ≤ 6 ^ 3 * L := by
    split
    next h =>
      obtain ⟨⟨hn₀, hi⟩, _, hd⟩ := h
      have hx (j : Fin n) : ‖(T.pos ∘ i) j‖ ≤ M := by
        have hj := hd j ⟨0, hn₀⟩
        rw [hi, hT.center, sub_zero] at hj
        exact (UniqueCFT.norm_le_euclidean_radius _).trans hj
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (b : Fin n → Posterior.Axis) :
          |Chain.weight n (polarization c) (T.pos ∘ i) b *
            Posterior.mixed ν T.signal T.velocity y n i b| ≤ L := by
        rw [abs_mul]
        exact mul_le_mul (Chain.weight_bound n c hM hx b)
          (Posterior.mixed_bound ha hB (hT.signal ν (Or.inl rfl)) hT.velocity y n i b)
          (abs_nonneg _) (by positivity)
      refine (Finset.sum_le_sum (fun b _ => hterm b)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Posterior.Axis, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_ofNat]
      rw [show (2 : ℝ) * 3 = 6 by norm_num]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hL
    next => rw [abs_zero]; positivity
  rw [chain, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
  have hfac : (n.factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  refine (mul_le_of_le_one_left (abs_nonneg _) hfac).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hsum i).trans ?_))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (card_le_dimension I) n).trans (pow_le_pow_right₀ (one_le_dimension I) hn)) (by positivity)

theorem strain_bound (hT : Regular β ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (c : Part) (y : I × Fin 2 → ℝ) :
    |Grid.strain ν M c T y| ≤
      scorePrice a B * M ^ 3 * dimension I ^ 3 * Posterior.size y ^ 3 := by
  refine (abs_add_le _ _).trans ((add_le_add (chain_bound hT ha hB hM c y 2 (by decide))
    (chain_bound hT ha hB hM c y 3 le_rfl)).trans_eq ?_)
  unfold scorePrice
  ring

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

attribute [instance] Plan.meas Plan.finite

variable (β) in
/-- The random terms are defined on one common probability space at each
cutoff. The deterministic bound on signals need not be uniform in the cutoff. -/
structure Plan.Valid (P : Plan) (ν : Law) (M a B D : ℝ) (r : ℕ) : Prop where
  measurable : MeasurablePlan M P.data
  regular : ∀ ω, Regular β ν r a B (P.data ω)
  bounded : ∃ L : ℝ, ∀ ω u σ, |(P.data ω).signal u σ| ≤ L
  channels : dimension P.I ≤ D * M ^ 3

variable {ν : Law} {r : ℕ} {a B D K ℓ M : ℝ} {P : Plan}

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid
end
