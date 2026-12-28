module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Power

/-! The continuous majorant on a sufficiently enlarged separation
cell pays for all nearby marks, with a choice of enlargement fixed
before the frame and the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Long.Cone.Calm (Tuned)
open Bridge.Chain.Adaptive (Record)
open Relative (duration)
open Threshold (free_at_chi)


variable {A ρ α γ κ : ℝ} {N T m : ℕ}

theorem Rate.near (hA : 1 ≤ A) (hρ : 0 ≤ ρ) (hr : ρ < 3) (hN : 1 ≤ N)
    (hg : 3/(N:ℝ) < 3-ρ) (ht : Tuned (3-ρ-3/(N:ℝ)) γ T m α κ) (D : ℕ) :
    ∃ L > (0:ℝ), ∃ t₀ : ℕ, ∀ i k t : ℕ, i+t = k → t₀ ≤ t → Record model ρ A k →
      let s := t/T
      m+2 ≤ k ∧ s+2 ≤ t ∧ 4 * 2^i ≤ 2^(k-s) ∧
      ∃ b ≤ k, (∀ B ≤ D, B*2^(k-s) + 2*2^(k-s) ≤ 2^b) ∧
        ((2:ℝ)^k/2^b)^(3/(N:ℝ)) * duration model ρ b ≤ L * scale k t κ := by
  let d := D+2
  obtain ⟨C,hC,hc⟩ := Moment.power free_at_chi hρ hr hA hN hg d
  let β := 3-ρ-3/(N:ℝ)
  refine ⟨C * (2:ℝ)^β,by positivity,d*T+m+4,?_⟩
  intro i k t hik ht₀ hk s
  have hT := ht.two
  have hs : s+2 ≤ t := by
    have : s ≤ t/2 := Nat.div_le_div_left hT (by decide)
    omega
  have hd : d ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  refine ⟨by omega,hs,?_,k-s+d,by omega,?_,?_⟩
  · rw [show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro B hB
    rw [← add_mul,add_comm (k-s) d,pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.add_le_add_right hB 2).trans Nat.lt_two_pow_self.le)
  have hu := unit_pos (t := 2^k) (one_le_pow₀ one_le_two)
  have hm := hc k s hd (by omega) hk
  refine hm.trans ?_
  have he : ((2:ℝ)^k)^3 * Qualification.amplitude model (2^k) = unit (2^k) := (unit_eq k).symm
  rw [he]
  unfold scale
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (close ht t) hC.le) hu.le).trans_eq (by unfold β; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
