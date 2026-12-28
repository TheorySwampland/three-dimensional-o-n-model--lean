module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Price

/-! Passing to the infimum of admissible prices and then taking
logarithms. The cap may depend on the width of the tested interval,
while the saving is uniform in its location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open Filter NonGaussian StatisticalMechanics PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal Scaling.Thermal.Length
open Weak (level)
open Weak.Lower (portion)
open Weak.Choose (width)
open Jump (tile)
open Region.Interval (value value_ge quotient)
open Suffix (logPrice)
open Critical (slidingConstant)

variable {A B l L M W j k : ℕ} {c C K e ξ T : ℝ}

theorem saving (hT : 0 ≤ T) (hM : 2 * rate c e ξ K C L ≤ (2:ℝ)^((M:ℝ)/30))
    (hjk : j+M ≤ k) :
    rate c e ξ K C L * ((↑(2^k:ℕ):ℝ)/↑(2^j:ℕ))^(-(9/140):ℝ) * (2*T) ≤
      (2:ℝ)^(-(M:ℝ)/60)*T := by
  have h₀ : (M:ℝ) ≤ ↑(k-j:ℕ) := by exact_mod_cast (show M ≤ k-j by omega)
  have he : (M:ℝ)/30 + (↑(k-j:ℕ):ℝ)*(-(9/140)) ≤ -(M:ℝ)/60 := by
    linarith only [h₀,Nat.cast_nonneg (α := ℝ) M]
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,quotient (by omega : j ≤ k)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hM
      (by positivity : 0 ≤ ((2:ℝ)^(k-j))^(-(9/140):ℝ))).trans ?_) hT)
  · ring
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_exponent_le one_le_two he)
  rw [Real.rpow_add two_pos,Real.rpow_natCast_mul two_pos.le]

def cap (C : ℝ) (B W M : ℕ) :=
  Real.logb 2 (max 1 (2 * (C * ((2:ℝ)^(W*M))^(B+8))))

theorem quote (hl : 4 ≤ l) (hA : 6 ≤ A) (hL : 6 ≤ L) (hl' : l < L)
    (hw : width L * 2^j ≤ 2^k) (ha : A*2^j ≤ 2^k)
    (hA' : 54 * slidingConstant * Weak.Lower.expense ≤ A)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion A/8)
    (hc : 0 < c) (hi : Remote.Inner betaChi c (2^j))
    (he : 12 * Critical.Drop.axial (XY.freeState betaChi) (L*2^j) ≤ c/2 * level betaChi (2^j)^2)
    (hsep : separated A L (2^k) (2^j)) (hK : 1 ≤ K) (he' : 0 < e) (hC : 0 ≤ C)
    (hM : 2 * rate (portion A) e ξ K C L ≤ (2:ℝ)^((M:ℝ)/30))
    (hjk : j+M ≤ k) (hk : k ≤ j+W*M)
    (hdiag : ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*2^j) (place o z)) q → ∀ D ⊆ tile (2^j) z, (↑(2^j:ℕ):ℝ)^3 ≤ D.card →
        Label.Diagonal.Local (graph P) q D (place o) (tile (2*2^j) z)
          K (e * level betaChi (2^j) ^ 2) (Qualification.amplitude (XY.freeState betaChi) (2^j)))
    (hcost : ∀ᶠ P : Side in atTop, Cost B l L (2^k) (2^j) (portion A) C P) :
    logPrice l k ≤ max (cap C B W M) (logPrice l j - (M:ℝ)/60) := by
  have hl₀ : 1 ≤ l := by omega
  have hj₀ : 0 < value l j := zero_lt_one.trans_le (value_ge hl₀ _)
  have ht : 1 ≤ 2^j := one_le_pow₀ one_le_two
  have hf : ∀ᶠ P : Side in atTop,
      Uniform P (ceiling (portion A) e ξ K C (2*value l j) L B (2^k) (2^j)) l (2^k) := by
    filter_upwards [twice hl₀ (2^j),eventual_full (2^k),hdiag,hcost,
      Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(4*2^k)))]
      with P hp hfull hd h hP
    refine h.uniform ht hL hl hl' hw hA hA' ha hi hc he hK he' (by positivity)
      hC hξ hu hsep hP hfull ?_ hp
    intro o z q hq
    exact hd o z q hq _ (Finset.Subset.refl _) (by rw [Jump.tile_card]; exact (Jump.tile_size ht).1)
  refine Suffix.quote_mono hj₀ (zero_lt_one.trans_le (value_ge hl₀ _))
    ((price_le hf).trans (max_le ((le_max_left ..).trans (le_max_left ..)) ?_))
  rw [ceiling]
  refine max_le_max ?_ (saving hj₀.le hM hjk)
  refine le_trans ?_ (le_max_right ..)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,quotient (by omega : j ≤ k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ one_le_two (by omega)) _) hC) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
end
