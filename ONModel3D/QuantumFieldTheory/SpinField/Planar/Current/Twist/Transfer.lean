module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Gain
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Block
public import ONModel3D.StatisticalMechanics.Prism.Column
public import ONModel3D.StatisticalMechanics.Prism.Kernel

/-! The transfer operator on a free square section. A chemical potential
is inserted on the central steps only. Bounding their matrix element by
the top of the transfer operator leaves a shorter aligned cylinder with
the same two boundary vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian StatisticalMechanics MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open FixedCenter.Large.Charge
open LeeYang (prior projection)
open Susceptibility.Ray (axes)
open scoped ComplexConjugate

abbrev base (R : ℕ) := LayerChain.face 0 (4 * R)

def potential (B : Finset Site) : C(Pattern 2 B, ℝ) :=
  ⟨action B 0, continuous_action _⟩

def wall (B : Finset Site) : C(Pattern 2 B, ℂ) :=
  ⟨fun s => (Real.exp (potential B s / 2 + projection (fun _ => betaChi) 0 s) : ℂ),
    Complex.continuous_ofReal.comp (((potential B).continuous.div_const 2).add
      (LeeYang.continuous_projection _ _)).rexp⟩

def link (B : Finset Site) (μ : ℝ) : C(Pattern 2 B × Pattern 2 B, ℂ) :=
  layerKernel betaChi (fun _ => (plane axes).turn) (fun _ => μ) (potential B)

abbrev step (B : Finset Site) (μ : ℝ) := op (prior ↥B 2) (link B μ)

def height (B : Finset Site) (μ : ℝ) : ℝ :=
  level betaChi (fun _ => (plane axes).turn) (fun _ => μ) (potential B)

/-- The count n refers to bonds between the variable slices. The
fixed spins are incorporated in the two copies of the boundary vector. -/
def aligned (B : Finset Site) (n : ℕ) : ℝ :=
  moment (prior ↥B 2) (step B 0) (wall B) n

/-- The first and last k steps are unshifted. -/
def shifted (B : Finset Site) (k m : ℕ) (μ : ℝ) : ℝ :=
  moment (prior ↥B 2) (step B μ) ((step B 0 ^ k) (wall B)) m

variable (B : Finset Site) (μ : ℝ)

theorem height_pos : 0 < height B μ :=
  level_pos betaChi_pos.le _ _ _

theorem step_positive : Positive (prior ↥B 2) (step B μ) :=
  layerKernel_positive betaChi_pos.le _ _

theorem shifted_nonneg (k m : ℕ) : 0 ≤ shifted B k m μ :=
  (step_positive B μ).moment_nonneg _ _

theorem shifted_zero (k m : ℕ) : shifted B k m 0 = aligned B (2 * k + m) := by
  rw [shifted, aligned, moment, moment, ← (step_positive B 0).pow_symm,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add,
    show k + m + k = 2 * k + m by omega]

theorem shifted_le (k m : ℕ) :
    shifted B k m μ ≤ height B μ ^ m * aligned B (2 * k) := by
  refine ((step_positive B μ).moment_le (bounded_top (link B μ)) _ _).trans_eq ?_
  have hz : shifted B k 0 μ = shifted B k 0 0 := by
    rw [shifted, shifted, moment_zero, moment_zero]
  exact congrArg (height B μ ^ m * ·) (hz.trans (shifted_zero B k 0))

theorem link_zero (x y : Pattern 2 B) :
    link B 0 (x, y) = ((Real.exp (potential B x / 2) *
      Prism.kernel 2 B betaChi x y * Real.exp (potential B y / 2) : ℝ) : ℂ) := by
  rw [Prism.kernel_apply]
  exact layerKernel_zero _ _ _ _

theorem wall_real (x : Pattern 2 B) : (wall B x).im = 0 ∧ 0 < (wall B x).re :=
  ⟨rfl, Real.exp_pos _⟩

theorem step_real {f : C(Pattern 2 B, ℂ)} (hf : ∀ x, (f x).im = 0 ∧ 0 < (f x).re)
    (x : Pattern 2 B) : (step B 0 f x).im = 0 ∧ 0 < (step B 0 f x).re := by
  let g := fun y => Real.exp (potential B x / 2) * Prism.kernel 2 B betaChi x y *
    Real.exp (potential B y / 2) * (f y).re
  have he : step B 0 f x = ((∫ y, g y ∂prior ↥B 2 : ℝ) : ℂ) := by
    rw [step, op_apply, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [g]
    rw [Complex.ofReal_mul, link_zero,
      show ((f y).re : ℂ) = f y from Complex.ext rfl (hf y).1.symm]
  rw [he, Complex.ofReal_re, Complex.ofReal_im]
  have hc : Continuous g := ((continuous_const.mul (Prism.kernel 2 B betaChi x).continuous).mul
    ((potential B).continuous.div_const 2).rexp).mul (Complex.continuous_re.comp f.continuous)
  exact ⟨rfl, integral_pos hc fun y => mul_pos
    (mul_pos (mul_pos (Real.exp_pos _) (Prism.kernel_pos _ _ _)) (Real.exp_pos _)) (hf y).2⟩

theorem aligned_pos (n : ℕ) : 0 < aligned B n := by
  let f := (step B 0 ^ n) (wall B)
  have hf : ∀ x, (f x).im = 0 ∧ 0 < (f x).re := by
    unfold f
    induction n with
    | zero => exact wall_real B
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact step_real B ih
  have he : dot (prior ↥B 2) (wall B) f =
      ((∫ x, (wall B x).re * (f x).re ∂prior ↥B 2 : ℝ) : ℂ) := by
    rw [dot, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [Complex.ofReal_mul,
      show ((wall B x).re : ℂ) = wall B x from Complex.ext rfl (wall_real B x).1.symm,
      show ((f x).re : ℂ) = f x from Complex.ext rfl (hf x).1.symm,
      Complex.conj_eq_iff_im.mpr (wall_real B x).1]
  change 0 < (dot _ _ f).re
  rw [he, Complex.ofReal_re]
  exact integral_pos ((Complex.continuous_re.comp (wall B).continuous).mul
    (Complex.continuous_re.comp f.continuous)) fun x => mul_pos (wall_real B x).2 (hf x).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
