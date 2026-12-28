module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
public import MaximalCorrelation.ConvexSequence

/-! A plane moves away from the support of the reading. Each increment
of the level increases the separation from its reflection by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Dipole
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

abbrev Reading := SpinConfiguration 2 → ℂ

def Local (A : Finset Site) (F : Reading) : Prop :=
  ∀ σ τ, Set.EqOn σ τ (↑A : Set Site) → F σ = F τ

def reflect (n : Normal) (k : ℤ) (F : Reading) : Reading :=
  fun σ => F (σ ∘ n.mirror k)

def echo (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal)
    (k : ℤ) (F : Reading) : ℝ :=
  realPair ν F (reflect n k F)

/-- The support lies behind the initial plane, in either orientation. -/
inductive Track (n : Normal) (A : Finset Site) : (ℕ → ℤ) → Prop where
  | right (k : ℤ) (h : ∀ x ∈ A, n.ht x ≤ k) : Track n A (fun j => k + j)
  | left (k : ℤ) (h : ∀ x ∈ A, k ≤ n.ht x) : Track n A (fun j => k - j)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal}
    {A : Finset Site} {F : Reading} {p : ℕ → ℤ}

theorem Track.gap (hp : Track n A p) {x y : Site} (hx : x ∈ A) (hy : y ∈ A) (j : ℕ) :
    (j : ℝ) ≤ ‖n.mirror (p j) y - x‖ := by
  have h : 2 * (j : ℤ) ≤ |n.ht (n.mirror (p j) y) - n.ht x| := by
    rw [n.ht_mirror]
    cases hp with
    | right k hk => exact le_trans (by have := hk x hx; have := hk y hy; dsimp only; omega) (le_abs_self _)
    | left k hk => exact le_trans (by have := hk x hx; have := hk y hy; dsimp only; omega) (neg_le_abs _)
  have hr : 2 * (j : ℝ) ≤ |(n.ht (n.mirror (p j) y) : ℝ) - n.ht x| := by exact_mod_cast h
  rw [← dist_eq_norm]
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp (hr.trans (n.ht_bound _ _))

theorem Track.nonneg (hp : Track n A p) (hr : IsReflectionPositiveState ν.toMeasure)
    (hc : Continuous F) (hf : Local A F) (j : ℕ) : 0 ≤ echo ν n (p j) F := by
  refine Reflection.complex_nonneg hr n A.finite_toSet ?_ hc hf
  cases hp with
  | right k hk => exact .inl fun x hx => (hk x hx).trans (by dsimp only; omega)
  | left k hk => exact .inr fun x hx => le_trans (by dsimp only; omega) (hk x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
end
