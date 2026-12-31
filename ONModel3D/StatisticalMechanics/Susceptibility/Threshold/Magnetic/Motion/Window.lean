module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Move

/-! Uniform bounds for arbitrary powers of a translated magnetic window.
The variance is translation invariant in the full lattice law. The
finite-volume moment comparison is made after placing the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion

open MeasureTheory Filter QuantumFieldTheory.SpinField
open Planar.Stress.Fixed Planar.Stress.Fixed.Construction
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Stress.Fixed.Construction.Displacement.Posterior (Local)
open Planar.Scaling.Thermal
open Detect (Row freeCube)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide
open scoped Topology ENNReal

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {r l R n s a b : ℕ} {i : Fin 2} {u : Site}

theorem power_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (i : Fin 2) (a : ℕ) : Continuous ((window ν r i)^a) :=
  (Signal.continuous_field _ _ _).pow a

theorem power_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (i : Fin 2) (a : ℕ) : Local r ((window ν r i)^a) := by
  refine ⟨.of_continuous (power_continuous ..), ?_⟩
  intro σ τ h
  exact congrArg (· ^ a) (Signal.field_dependsOn _ (fun _ => (scale ν r)⁻¹) i h)

theorem window_neg (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2)
    (σ τ : SpinConfiguration 2) (he : ∀ x, (τ x).val = -(σ x).val) :
    window ν r i τ = -window ν r i σ := by
  have hh (x) : (τ x).val i = -(σ x).val i := by rw [he]; rfl
  simp only [window, Signal.field, hh, mul_neg, Finset.sum_neg_distrib]

theorem power_odd (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (i : Fin 2) {a : ℕ} (ha : Odd a) (σ τ : SpinConfiguration 2)
    (he : ∀ x, (τ x).val = -(σ x).val) :
    ((window ν r i)^a) τ = -((window ν r i)^a) σ := by
  rw [Pi.pow_apply, Pi.pow_apply, window_neg ν r i σ τ he, ha.neg_pow]

private theorem field_shift (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ)
    (i : Fin 2) (u : Site) :
    slide u (window ν r i) =
      Signal.field (move u (box r)) (fun _ => (scale ν r)⁻¹) i := by
  funext σ
  rw [Signal.field, move, Finset.sum_map]
  rfl

private theorem variance_shift (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : ℕ) (u : Site) :
    Signal.variance ν (move u (box r)) (fun _ => (scale ν r)⁻¹) =
      Signal.variance ν (box r) (fun _ => (scale ν r)⁻¹) := by
  simp only [Signal.variance, move, Finset.sum_map, Equiv.coe_toEmbedding,
    Equiv.coe_addLeft, add_sub_add_left_eq_sub]

theorem shift_moment (hν : Row β ν) (hr : 1 ≤ r) (hu : u ∈ box l) (hR : r+l ≤ 4*R)
    (ha : a ≤ n) (i : Fin 2) (p : ℕ) :
    (∫ σ, |(slide u ((window ν r i)^a)) σ|^(2*p) ∂(freeCube β R).toMeasure) ≤
      fee n p := by
  have hs : move u (box r) ⊆ box (4*R) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    change u + x ∈ box (4*R)
    rw [Critical.mem_box_norm]
    exact (norm_add_le _ _).trans ((add_le_add (Critical.mem_box_norm.mp hu)
      (Critical.mem_box_norm.mp hx)).trans (by exact_mod_cast (show l + r ≤ 4*R by omega)))
  have he (σ) : |(slide u ((window ν r i)^a)) σ|^(2*p) =
      Signal.field (move u (box r)) (fun _ => (scale ν r)⁻¹) i σ ^ (2*(a*p)) := by
    rw [← field_shift, show slide u ((window ν r i)^a) = (slide u (window ν r i))^a from rfl,
      Pi.pow_apply, (even_two_mul p).pow_abs, ← pow_mul, mul_left_comm]
  simp_rw [he]
  have h := Detect.Signal.integral_even_volume_le hν hs
    (fun _ => (scale ν r)⁻¹) i (a*p)
  rw [variance_shift] at h
  refine h.trans (le_trans ?_ (fee_le ha p))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Detect.Signal.variance_nonneg hν _ _) (Detect.Displacement.Fold.variance hν hr) _)
      (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Motion
end
