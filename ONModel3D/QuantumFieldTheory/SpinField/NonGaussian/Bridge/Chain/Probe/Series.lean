module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Even
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Sample

/-! Identify the even source coefficients with the exact normalized moments of the magnetic taps and the prescribed oriented background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (projection mean continuous_projection)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open Prediction hiding unit
open Projection
open scoped ComplexConjugate

open StatisticalMechanics.LeeYang
open LeeYang.Truncation
open scoped Topology

def tilted (g : Graph I E) (w q : I → ℝ) (p n : I → ℕ) (k : ℕ) :=
  ((tap w)^[2*k] (base g)) p n q / vacuum g q / pairing k

theorem empty (g : Graph I E) (w q : I → ℝ) :
    tilted g w q 0 0 = power g w q := by
  funext k
  rw [tilted,moment,power]
  have he : (fun σ => field w q σ ^ (2*k) * atom q 0 0 σ) =
      fun σ => 4^k * (projection (profile w q) 0 σ)^(2*k) := by
    funext σ
    rw [atom,Clone.term_zero,Complex.one_re,mul_one,field,mul_pow,
      pow_mul (2:ℝ),show (2:ℝ)^2 = 4 by norm_num]
  rw [he,mean_const_mul,pairing]
  have hh := coeff_eq g w q k
  rw [LeeYang.momentCoeff,moments] at hh
  field_simp at hh ⊢
  linarith only [hh]

theorem section_eq (g : Graph I E) (w q : I → ℝ) {l : List (Beam I)}
    (he : ∀ σ, tags 0 l σ = (-Complex.I)^(2*m) * Clone.term q p n (XY.points I σ)) :
    sectionCoeff (LY.energy g q) 0 (magnet w q) l =
      fun j => (-1:ℝ)^m * pack (tilted g w q p n) j := by
  have hp (j : ℕ) : (-Complex.I)^(2*j) = (↑((-1:ℝ)^j) : ℂ) := by
    rw [pow_mul,neg_sq,Complex.I_sq]
    push_cast
    rfl
  have hh (j : ℕ) (σ) :
      signal 0 (magnet w q) σ ^ (2*j) * tags 0 l σ =
      ((↑((-1:ℝ)^m * ((-1:ℝ)^j * field w q σ^(2*j))) : ℂ) *
        Clone.term q p n (XY.points I σ)) := by
    rw [he,magnet_signal,mul_pow,hp,hp]
    push_cast
    ring
  funext j
  rcases Nat.even_or_odd j with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show j = 2*k by omega,pack_even,sectionCoeff]
    simp_rw [hh,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
      mul_assoc]
    rw [mean_const_mul,mean_const_mul,tilted,moment,pairing]
    unfold atom
    field_simp
  rw [show j = 2*k+1 by omega,sectionCoeff,pack_odd,mul_zero]
  have ho (σ : I → Spin 2) :
      (signal 0 (magnet w q) σ ^ (2*k+1) * tags 0 l σ).re =
        (-1:ℝ)^m * (-1:ℝ)^k * (field w q σ^(2*k+1) *
          (Clone.term q p n (XY.points I σ)).im) := by
    rw [pow_succ',mul_assoc,hh,magnet_signal]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.neg_im,Complex.neg_re,Complex.I_re,Complex.I_im,pow_succ]
    ring
  simp_rw [ho]
  rw [mean_const_mul,imaginary,mul_zero,zero_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
