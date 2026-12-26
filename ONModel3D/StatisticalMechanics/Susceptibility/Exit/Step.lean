module

public import ONModel3D.StatisticalMechanics.Susceptibility.Exit.Mask
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Step

/-! A source column solves the transfer equation with a diagonal stop.
Linear combinations of columns bound the corresponding sums over prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit

open QuantumFieldTheory.SpinField.NonGaussian
open Bridge
open Average.Transfer (Reading hold step step_eval load paths paths_le out out_apply propagate)

variable {V E : Type} [Fintype V] [Fintype E] (g : Bridge.Graph V E) {q : V → ℝ}

def zeroPoint : Reading V := ⟨vacuum g, continuous_vacuum g⟩

def column (y x : V) : Reading V := ⟨fun q => source g q x y, continuous_source g x y⟩

def combined (f : V → ℝ) : V → Reading V := ∑ y, f y • column g y

theorem combined_apply (f : V → ℝ) (x : V) (q : V → ℝ) :
    combined g f x q = ∑ y, f y * source g q x y := by
  simp only [combined, Finset.sum_apply, Pi.smul_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rfl

theorem combined_nonneg {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) (x : V) (q : V → ℝ) :
    0 ≤ combined g f x q := by
  rw [combined_apply]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (source_nonneg _ _ _ _)

variable [DecidableEq V]

theorem column_step (hq : 0 ≤ q) (x y : V) :
    column g y x q = (if x = y then hold x (zeroPoint g) q else 0) + Average.Transfer.step g (column g y) x q := by
  rw [step_eval]
  exact source_step g q hq x y

theorem combined_step (hq : 0 ≤ q) (f : V → ℝ) (x : V) :
    combined g f x q = load f (zeroPoint g) x q + Average.Transfer.step g (combined g f) x q := by
  simp only [combined, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, column_step g hq,
    mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rfl

/-- Iterate through the first exit by comparing a subsolution to the
linear combination of columns. The residual uncompleted paths vanish
by the factorial estimate for the holding integrals. -/
theorem subsolution_le {F : V → Reading V} {f : V → ℝ} (hf : ∀ y, 0 ≤ f y)
    (h : ∀ x q, 0 ≤ q → q ≤ 1 → F x q ≤ load f (zeroPoint g) x q + Average.Transfer.step g F x q)
    (x : V) :
    F x 1 ≤ ∑ y, f y * source g 1 x y := by
  let b : V → ℝ := Pi.single x 1
  have hb (z : V) : 0 ≤ b z := by simp only [b, Pi.single_apply]; split <;> simp
  have he (G : V → Reading V) : out b G 1 = G x 1 := by simp [out_apply, b, Pi.single_apply]
  rw [← combined_apply, ← he F]
  refine propagate g b hb h (fun n => ?_)
  rw [he]
  exact paths_le g n zero_le_one (fun y r _ _ => combined_nonneg g hf y r)
    (fun y _ hr _ => (combined_step g hr f y).ge) x

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit
end
