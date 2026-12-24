module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.FluxPositive

/-! The diagonal form at a fixed tangential momentum. With the phases of the
levels and of the two bond midpoints removed, the response through a diagonal
plane has a positive Hankel matrix of cosine coefficients in the normal
momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Set Ward
open scoped ComplexConjugate

/-- A unit phase with a real exponent. -/
def turn (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

theorem turn_mul (x y : ℝ) : turn x * turn y = turn (x + y) := by
  rw [turn, turn, turn, ← Complex.exp_add]
  push_cast
  ring_nf

theorem conj_turn (x : ℝ) : conj (turn x) = turn (-x) := by
  rw [turn, turn, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem turn_re (x : ℝ) : (turn x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x

theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem wave_sheared (x : Site) (t : ℝ) (p : Fin 2 → ℝ) :
    wave x (shear (Fin.cons t p)) = turn (t * x 0 + (p 0 - t) * x 1 + p 1 * x 2) := by
  obtain ⟨n, hn⟩ := exists_wrap (p 0 - t)
  have h : (∑ i, shear (Fin.cons t p) i * (x i : ℝ)) =
      t * x 0 + (p 0 - t) * x 1 + p 1 * x 2 - ((n * x 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Fin.sum_univ_three]
    change t * (x 0 : ℝ) + wrap (p 0 - t) * (x 1 : ℝ) + p 1 * (x 2 : ℝ) = _
    rw [hn]
    push_cast
    ring
  rw [wave, h, turn, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(n * x 1), ?_⟩
  push_cast
  ring

variable {K : Fin 3 → Fin 3 → Site → ℝ} {P : Fin 3 → Fin 3 → Momentum → ℂ} {C : ℝ}

/-- The response through the diagonal plane, in the normal lattice momentum. -/
def fluxProfile (P : Fin 3 → Fin 3 → Momentum → ℂ) (p : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (P 0 0 (shear (Fin.cons t p))).re + (P 1 1 (shear (Fin.cons t p))).re -
    2 * (turn (-(t - p 0 / 2)) * P 1 0 (shear (Fin.cons t p))).re

/-- The coefficients of the bonds along the two axes at one level. -/
def levelPhase (p : Fin 2 → ℝ) (s : ℝ) {N : ℕ} (c : Fin N → ℝ) (i : Fin N) : ℂ :=
  c i * turn (-(p 0 * i.val / 2) + s * p 0 / 4)

theorem entry_phase (h : RegularTensor K P C) (p : Fin 2 → ℝ) {N : ℕ} (c : Fin N → ℝ)
    (i j : Fin N) (t : ℝ) :
    entry P (levelPhase p (-1) c i) (levelPhase p 1 c i) (levelPhase p (-1) c j)
      (levelPhase p 1 c j) ![(j.val : ℤ), -(i.val : ℤ), 0] (shear (Fin.cons t p)) =
      ((c i * c j * fluxProfile P p t : ℝ) : ℂ) *
        turn (((i.val + j.val : ℕ) + 1 : ℝ) * (t - p 0 / 2)) := by
  let k := shear (Fin.cons t p)
  have hr (l : Fin 3) : ((P l l k).re : ℂ) = P l l k :=
    Complex.conj_eq_iff_re.mp (h.hermitian l l k).symm
  have hz : P 0 1 k = conj (P 1 0 k) := h.hermitian 1 0 k
  have hg : (fluxProfile P p t : ℂ) = P 0 0 k + P 1 1 k -
      turn (-(t - p 0 / 2)) * P 1 0 k - turn (t - p 0 / 2) * P 0 1 k := by
    have hs := Complex.add_conj (turn (-(t - p 0 / 2)) * P 1 0 k)
    rw [map_mul, conj_turn, neg_neg, ← hz] at hs
    unfold fluxProfile
    push_cast
    rw [hr 0, hr 1]
    push_cast at hs
    linear_combination hs
  have hw : wave ![(j.val : ℤ), -(i.val : ℤ), 0] k = turn (t * j.val - (p 0 - t) * i.val) := by
    rw [wave_sheared]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  have h₁ : wave (-Pi.single 1 1) k = turn (t - p 0) := by
    rw [wave_sheared]
    congr 1
    simp
  have h₂ : wave (Pi.single 0 1) k = turn t := by
    rw [wave_sheared]
    congr 1
    simp
  have h₃ : wave (Pi.single 0 1 - Pi.single 1 1) k = turn (2 * t - p 0) := by
    rw [wave_sheared]
    congr 1
    simp
    ring
  have hm (r s : ℝ) (q x : ℝ) (hx : t * j.val - (p 0 - t) * i.val + (p 0 * i.val / 2 - r * p 0 / 4 +
      (-(p 0 * j.val / 2) + s * p 0 / 4) + q) = ((i.val + j.val : ℕ) + 1 : ℝ) * (t - p 0 / 2) + x) :
      turn (t * j.val - (p 0 - t) * i.val) *
        (conj (levelPhase p r c i) * levelPhase p s c j * turn q) =
        ((c i * c j : ℝ) : ℂ) * (turn (((i.val + j.val : ℕ) + 1 : ℝ) * (t - p 0 / 2)) * turn x) := by
    unfold levelPhase
    rw [map_mul, Complex.conj_ofReal, conj_turn, turn_mul _ x, ← hx, ← turn_mul _ (_ + q),
      ← turn_mul _ q, ← turn_mul (_ - _) (_ + _),
      show -(-(p 0 * i.val / 2) + r * p 0 / 4) = p 0 * i.val / 2 - r * p 0 / 4 by ring]
    push_cast
    ring
  have m₁ := hm (-1) (-1) 0 (-(t - p 0 / 2)) (by push_cast; ring)
  have m₂ := hm (-1) 1 (t - p 0) 0 (by push_cast; ring)
  have m₃ := hm 1 (-1) t 0 (by push_cast; ring)
  have m₄ := hm 1 1 (2 * t - p 0) (t - p 0 / 2) (by push_cast; ring)
  have h₀ : turn 0 = 1 := by simp [turn]
  rw [h₀, mul_one] at m₁ m₂ m₃
  change entry P _ _ _ _ _ k = _
  rw [entry, hw, h₁, h₂, h₃, Complex.ofReal_mul, hg]
  linear_combination -P 1 0 k * m₁ + P 1 1 k * m₂ + P 0 0 k * m₃ - P 0 1 k * m₄

theorem fluxWave_re (h : RegularTensor K P C) (p : Fin 2 → ℝ) {N : ℕ} (c : Fin N → ℝ) (t : ℝ) :
    (fluxWave P (levelPhase p (-1) c) (levelPhase p 1 c) (shear (Fin.cons t p))).re =
      fluxProfile P p t *
        ∑ i, ∑ j, c i * c j * Real.cos (((i.val + j.val : ℕ) + 1 : ℝ) * (t - p 0 / 2)) := by
  rw [fluxWave, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_phase h, Complex.re_ofReal_mul, turn_re]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
