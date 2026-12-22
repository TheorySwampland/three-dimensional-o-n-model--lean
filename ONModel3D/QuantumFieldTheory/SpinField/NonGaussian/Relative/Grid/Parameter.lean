module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Flow

/-! Choose one auxiliary spacing and one column constant for the
whole recursion. The order and subdivision ratio are fixed first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak
open Qualification (amplitude amplitude_pos)

structure Parameter (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (m n : ℕ) where
  k : ℕ
  D : ℕ
  C : ℝ
  Z : ℝ
  H : ℝ
  spread : 2^(n+1)*(D+2) ≤ 2^k
  pos : 0 < D
  large : 1 ≤ C
  drop : ∀ r : ℕ, 0 < r → axial ν (D*r) ≤ small m * axial ν r
  strong : Full ν m D C
  columnPos : 0 < Z
  column : Column ν ρ k Z
  width : 72 * ((2:ℝ)^(k+2))^ρ ≤ H
  price : 1024 * Z * ((2:ℝ)^k)^3 ≤ H

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ} {m n i l : ℕ}

theorem parameter (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m n : ℕ) : Nonempty (Parameter ν ρ m n) := by
  obtain ⟨D,C,hD,hC,hd,hf⟩ := full hν m
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2^(n+1)*(D+2)) (by decide : (1:ℕ) < 2)
  obtain ⟨Z,hZ,h⟩ := column hν hρ hρ' k
  exact ⟨⟨k,D,C,Z,max _ _,hk.le,hD,hC,hd,hf,hZ,h,le_max_left _ _,le_max_right _ _⟩⟩

namespace Parameter
variable (s : Parameter ν ρ m n)

def coefficient := overhead m * s.C * s.H^m

theorem positive : 0 < s.H :=
  lt_of_lt_of_le (by positivity) s.width

theorem coefficient_pos (hm : 0 < m) : 0 < s.coefficient :=
  mul_pos (mul_pos (overhead_pos hm) (zero_lt_one.trans_le s.large)) (pow_pos s.positive _)

theorem inside (hi : i = n+(l+1)) (hl : s.k+2 ≤ l) :
    (s.D * 2^(i-s.k) + 2 * 2^(i-s.k)) ≤ 2^l := by
  rw [← Nat.add_mul]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(n+1))
  rw [← Nat.mul_assoc,← pow_add]
  refine (Nat.mul_le_mul_right _ s.spread).trans ?_
  rw [← pow_add,show s.k+(i-s.k) = n+1+l by omega]

theorem amp (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (hi : s.k+2 ≤ i) :
    72 * amplitude ν (2^(i-s.k)/4) ≤ s.H * NearLeg.width ν ρ i := by
  have he : 2^(i-s.k)/4 = 2^(i-(s.k+2)) := by
    rw [show i-s.k = i-(s.k+2)+2 by omega,pow_add]
    exact Nat.mul_div_cancel _ (by decide : 0 < 4)
  rw [he]
  have ha := Long.Range.self_le_dyadicWeight (amplitude ν) ρ (i-(s.k+2))
  have hu := ha.trans (width_shift hν hρ i (s.k+2))
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 72)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right s.width (width_pos hν _ _).le

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
