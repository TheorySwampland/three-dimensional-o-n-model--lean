module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Coarse
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Approximation
import Mathlib.Tactic

/-! Separating the fourth cumulant and the deterministic spectral approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
open Excess (lower upper)
open Real

def Connected (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
    upper δ L ^ 2 * |magnetic N L β ρ m r t ^ 2 * longitudinal N L β ρ m r t -
      m^2 * pairing N L β ρ m r t| ≤ ε

theorem curvature_envelope (N : ℕ+) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ L t, lower δ L ≤ t →
      |d N * curvature r t| ≤ K * upper δ L ^ 2 := by
  obtain ⟨C,hC,h⟩ := regularPart_le hr
  have hd := d_nonneg N
  refine ⟨1 + d N * (1 + C), by positivity, ?_⟩
  intro L t ht
  have hp := (Excess.lower_pos δ L).trans_le ht
  have hl : 1 ≤ upper δ L := Real.one_le_rpow (by exact_mod_cast L.pos) hδ.le
  have hs : 1/t^2 ≤ upper δ L ^ 2 := by
    rw [Excess.lower_eq] at ht
    have h₀ := (inv_le_iff_one_le_mul₀ (Excess.upper_pos δ L)).mp ht
    rw [div_le_iff₀ (pow_pos hp _), ← mul_pow]
    exact one_le_pow₀ (by rw [mul_comm]; exact h₀)
  have hv := (h _ hp).trans (le_mul_of_one_le_right hC.le
    (show 1 ≤ upper δ L ^ 2 from one_le_pow₀ hl))
  rw [curvature_eq hr hp, abs_of_nonneg (mul_nonneg hd
    (add_nonneg (by positivity) (regularPart_nonneg _ _)))]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hs hv) hd,sq_nonneg (upper δ L)]

theorem normalize_error {a b x y z K q : ℝ} (hm : 0 < m) (hb : 1 ≤ b)
    (hx : |x| ≤ K*b^2) (hc : b^2 * |a^2*y-m^2*z| ≤ q)
    (hv : b^2 * |z-x| ≤ q) (ha : b^4 * |a^2-m^2| ≤ q) (hq : q ≤ m^2/2) :
    b^2 * |y-x| ≤ (1+m^2+K)*q / (m^2/2) := by
  have hh := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hb)).trans (ha.trans hq)
  have hp : m^2/2 ≤ a^2 := by linarith only [(abs_le.mp hh).1]
  have hk : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans hx) (pow_pos (zero_lt_one.trans_le hb) _)
  have he : |a^2*(y-x)| ≤ |a^2*y-m^2*z| + m^2*|z-x| + |a^2-m^2| * |x| := by
    rw [show a^2*(y-x) = (a^2*y-m^2*z)+m^2*(z-x)-(a^2-m^2)*x by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (a^2-m^2)]
    exact add_le_add_left ((abs_add_le _ _).trans_eq
      (by rw [abs_mul (m^2), abs_of_nonneg (sq_nonneg m)])) _
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)] at he
  rw [le_div_iff₀ (by positivity : 0 < m^2/2)]
  refine (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ b^2 * |y-x|)).trans ?_
  have h₀ := mul_le_mul_of_nonneg_left he (sq_nonneg b)
  have h₁ := mul_le_mul_of_nonneg_left hx (mul_nonneg (sq_nonneg b) (abs_nonneg (a^2-m^2)))
  linarith only [h₀,h₁,hc,mul_le_mul_of_nonneg_left hv (sq_nonneg m),
    mul_le_mul_of_nonneg_left ha hk]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
