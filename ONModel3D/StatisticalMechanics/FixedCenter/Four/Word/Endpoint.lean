module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Integral
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic.Quadratic

/-! Recovering the polynomial endpoint from its angular character and the
two recorded moduli. The identity includes sites where one projection is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}
open Four.Normal (parts)
open scoped ComplexConjugate

theorem polar_harmonic (z w : ℂ) (k : ℕ) :
    (‖z‖ * ‖w‖) ^ k * XY.re (((parts z).2 / (parts w).2) ^ k) =
      (z ^ k * conj (w ^ k)).re := by
  have hz (u : ℂ) : (‖u‖ : ℂ) * ((parts u).2 : ℂ) = u := Normal.polar_parts u
  rw [XY.re, ← Complex.re_ofReal_mul, Complex.ofReal_pow, Complex.ofReal_mul,
    Circle.coe_pow, ← mul_pow, map_pow, ← mul_pow, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj]
  have hw := congrArg conj (hz w)
  rw [map_mul, Complex.conj_ofReal] at hw
  rw [mul_mul_mul_comm, hz, hw]

theorem endpoint (G : Graph N V E) (s : ℝ) (x : Snapshot N V E) (i : V) (k : ℕ) :
    amplitude G (View.record G s x) i k * observe G s (anchor i k) x =
      Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) := by
  rw [View.record, amplitude_clear, observe, anchor, ContinuousMonoidHom.pow_apply]
  exact polar_harmonic (G.A x.1.1 i true) (G.A x.1.1 i false) k

theorem amplitude_le (G : Graph N V E) (p : Profile N V E) (i : V) (k : ℕ) :
    amplitude G p i k ≤ 1 :=
  pow_le_one₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((mul_le_of_le_one_right (norm_nonneg _) (Elevate.norm_A G p.1.1 i false)).trans
      (Elevate.norm_A G p.1.1 i true))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
