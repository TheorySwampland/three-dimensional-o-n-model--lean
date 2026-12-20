module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Representation
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Pair
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Growth
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Pressure
import Mathlib.Tactic.Ring

/-! Half-step interpolation of the true edge expectations in
prism/sampling.md, lines 18–30. The cyclic space suffices for all
powers of the common end vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable {A : Transfer X} {D : C(X × X,ℝ)} {K : ℝ}
variable {L r : ℕ} {M : E →L[ℝ] E →L[ℝ] ℝ}

def interpolant (A : Transfer X) (M : E →L[ℝ] E →L[ℝ] ℝ) (L : ℕ) (z : ℂ) : ℂ :=
  pair M L z / ((A.partition (2*L) / A.scale^(2*L) : ℝ) : ℂ)

theorem interpolant_nat (hM : ∀ p q, M (poly p) (poly q) = cyclicForm A D p q)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i+1+j = 2*L) {z : ℂ}
    (h₁ : (L : ℂ) - 1/2 + z = i) (h₂ : (L : ℂ) - 1/2 - z = j) :
    interpolant A M L z = ((∫ x, D x ∂(A.edge i j).toMeasure : ℝ) : ℂ) := by
  rw [interpolant,pair_nat M hi hj h₁ h₂,hM,cyclicForm_pow,← A.observable_edge,hij,
    ← Complex.ofReal_div]
  exact congrArg Complex.ofReal (div_div_div_cancel_right₀ (pow_pos A.scale_pos _).ne' _ _)

theorem norm_interpolant_le (hK : 0 ≤ K)
    (hb : ∀ f g, ‖M f g‖ ≤ K * Real.sqrt (energy A.spectral.toMeasure f) *
      Real.sqrt (energy A.spectral.toMeasure g)) (hr : 0 < r) (hrL : r < L)
    (z : ℂ) (hz : |z.re| ≤ r) :
    ‖interpolant A M L z‖ ≤ 4*K * Real.exp (A.secant L r * |z.re|) := by
  have hx := exponent_pos hrL hz
  have h := norm_complexify_cpow_le A.spectral.toMeasure hK hb hx.1 hx.2
  have h₁ : 1 + 2 * ((L : ℂ) - 1/2 + z).re = 2 * (L:ℝ) + 2*z.re := by
    simp only [Complex.add_re,Complex.sub_re,Complex.natCast_re,
      Complex.div_ofNat_re,Complex.one_re]
    ring
  have h₂ : 1 + 2 * ((L : ℂ) - 1/2 - z).re = 2 * (L:ℝ) - 2*z.re := by
    simp only [Complex.sub_re,Complex.natCast_re,Complex.div_ofNat_re,Complex.one_re]
    ring
  rw [h₁,h₂,mul_assoc (4*K)] at h
  have hv := div_pos (A.partition_pos (2*L)) (pow_pos A.scale_pos (2*L))
  rw [interpolant,norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le,div_le_iff₀ hv]
  exact h.trans ((mul_le_mul_of_nonneg_left (A.spectral_bound hr hrL hz)
    (mul_nonneg (by norm_num) hK)).trans_eq (by ring))

theorem Dominated.interpolate (h : Dominated A D K) (hr : 0 < r) (hrL : r < L) :
    ∃ f : ℂ → ℂ, (∀ z : ℂ, |z.re| ≤ r → DifferentiableAt ℂ f z) ∧
      (∀ z : ℂ, |z.re| ≤ r → ‖f z‖ ≤ 4 * K * Real.exp (A.secant L r * |z.re|)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j → i+1+j = 2*L →
        ∀ z : ℂ, (L : ℂ) - 1/2 + z = i → (L : ℂ) - 1/2 - z = j →
          f z = ((∫ x, D x ∂(A.edge i j).toMeasure : ℝ) : ℂ) := by
  obtain ⟨M,hM,hb⟩ := h.represent
  exact ⟨interpolant A M L,fun _ hz => (differentiableAt_pair M hrL hz).div_const _,
    norm_interpolant_le h.nonneg hb hr hrL,fun _ _ hi hj hij _ =>
      interpolant_nat hM hi hj hij⟩

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
