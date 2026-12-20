module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Energy
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Complexify
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Power
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! Spectral insertion at a half-step and recovery of its polynomial
samples, ising-ii/prism/sampling.md, lines 18–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

variable (D : E →L[ℝ] E →L[ℝ] ℝ)

def pair (L : ℕ) (z : ℂ) : ℂ :=
  complexify D (cpow ((L : ℂ) - 1/2 + z)) (cpow ((L : ℂ) - 1/2 - z))

theorem exponent_pos {L r : ℕ} (hrL : r < L) {z : ℂ} (hz : |z.re| ≤ r) :
    0 < ((L : ℂ) - 1/2 + z).re ∧ 0 < ((L : ℂ) - 1/2 - z).re := by
  have h : (r : ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt hrL
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re,
    Complex.one_re]
  constructor <;> linarith

theorem differentiableAt_pair {L r : ℕ} (hrL : r < L) {z : ℂ} (hz : |z.re| ≤ r) :
    DifferentiableAt ℂ (pair D L) z := by
  obtain ⟨h₁, h₂⟩ := exponent_pos hrL hz
  have h : DifferentiableAt ℂ (fun w : ℂ => (L : ℂ) - 1/2) z := differentiableAt_const _
  have hp := (differentiableAt_cpow h₁).comp z (h.add differentiableAt_id)
  have hm := (differentiableAt_cpow h₂).comp z (h.sub differentiableAt_id)
  exact ((complexify D).differentiableAt.comp z hp).clm_apply hm

private theorem cpow_nat {i : ℕ} (hi : 0 < i) (t : Set.Icc (0 : ℝ) 1) :
    cpow i t = (poly (Polynomial.X ^ i) t : ℂ) := by
  have hp : 0 < (i : ℂ).re := by rw [Complex.natCast_re]; exact Nat.cast_pos.mpr hi
  rw [cpow_apply hp, Complex.cpow_natCast, poly_apply, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.ofReal_pow]

theorem pair_nat {L i j : ℕ} (hi : 0 < i) (hj : 0 < j) {z : ℂ}
    (h₁ : (L : ℂ) - 1/2 + z = i) (h₂ : (L : ℂ) - 1/2 - z = j) :
    pair D L z = (D (poly (Polynomial.X ^ i)) (poly (Polynomial.X ^ j)) : ℂ) := by
  rw [pair, h₁, h₂]
  exact complexify_ofReal D (cpow_nat hi) (cpow_nat hj)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
