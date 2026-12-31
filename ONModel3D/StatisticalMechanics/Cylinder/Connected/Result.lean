module

public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Comparison
public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Derivative
import Mathlib.Tactic

/-! The connected fourth-order estimate and the field equation for each
spectral intensity hold throughout the same window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open MeasureTheory ProbabilityTheory Filter Shape
open Excess (lower upper)

variable {N L : ℕ+} {β ρ m δ t K : ℝ} {r : ℕ} [NeZero r]

theorem normalization (hm : 0 < m) :
    magnetic N L β ρ m r t ^ 2 * longitudinal N L β ρ m r t - m^2 * pairing N L β ρ m r t =
      scaleField L ρ m ^ 2 / 4 * remainder N L β ρ m r t := by
  have hL := width_pos L
  have he : m^2 * pairing N L β ρ m r t =
      scaleField L ρ m ^ 2 / 2 *
        ∑ i : Fin N, ∑ p : Box L r, spectrum N L β ρ m r t i (represent L r p) ^ 2 := by
    rw [pairing, ← mul_div_assoc, div_mul_eq_mul_div]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [scaledSpectrum,scaleField]
    field_simp
  rw [he,longitudinal,remainder]
  ring

theorem normalized_bound (hm : 0 < m) (δ : ℝ)
    (hk : |remainder N L β ρ m r t| ≤ K * hundredth L ^ 399) :
    upper δ L ^ 2 * |magnetic N L β ρ m r t ^ 2 * longitudinal N L β ρ m r t -
      m^2 * pairing N L β ρ m r t| ≤
      ((ρ/m)^2 / 4 * K) * (upper δ L ^ 2 / hundredth L) := by
  rw [normalization hm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ scaleField L ρ m ^ 2 / 4)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (by positivity))
    (sq_nonneg _)).trans_eq ?_
  rw [scaleField, ← hundredth_pow L]
  have hx := hundredth_pos L
  field_simp

theorem result (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/1000)
    (hB : Block N β ρ m r δ) (hC : Cone N β ρ m r) (hI : Rough N β ρ m r δ) :
    Shape.Connected N β ρ m r δ ∧ Riccati N β ρ m r δ := by
  obtain ⟨B,hB,hb⟩ := hB
  obtain ⟨C,hC,hc⟩ := hC
  obtain ⟨I,hI,hi⟩ := hI
  let D := I * m^2 / ρ
  let A := (4*C * (m/ρ)^3 / r) * (8 * N.val * (r:ℝ))^2
  let J := varianceCost (B*r) A (mass N * D^2) (mass N * loss D)
  let K := covarianceCost (B*r) A (D^2) (loss D)
  have he : ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      |remainder N L β ρ m r t| ≤ J * hundredth L ^ 399 ∧
      ∀ (i : Fin N) (p : Box L r),
        |magnetic N L β ρ m r t * covariance (Multiplier.F N L β ρ m r t i p)
          (QuantumFieldTheory.SpinField.Critical.Activation.total 0) (ensemble N L β ρ m r t) +
          spectrum N L β ρ m r t i (represent L r p)^2| ≤ K * hundredth L ^ 399 := by
    filter_upwards [hb,hi] with L hL hL' t ht
    obtain ⟨n,hn,hn₀,hn₁,hv⟩ := hL t ht
    exact comparison hρ hm hd ht.1 hB hC hI hn hn₀ hn₁ hv
      (hc L t ((Excess.lower_pos δ L).trans_le ht.1)) (hL' t ht)
  constructor
  · intro ε hε
    have h := (relative_limit hd).const_mul ((ρ/m)^2 / 4 * J)
    rw [mul_zero] at h
    filter_upwards [he,h.eventually_le_const hε] with L hL hL' t ht
    exact (normalized_bound hm δ (hL t ht).1).trans hL'
  have hr := NeZero.pos r
  have ha : 0 < A := by unfold A; positivity
  have hl := loss_nonneg D
  refine ⟨K,by unfold K covarianceCost; positivity,?_⟩
  filter_upwards [he] with L hL t ht i k hk
  rw [← represent_residue hk, ← error_scale]
  exact ⟨_,spectrum_deriv β ρ m t i (residue L r k),(hL t ht).2 i (residue L r k)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
