module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Select

/-! At an outer peak the slow-growth alternative is impossible.
For every prescribed minimum delay, a suitable earlier annulus
therefore occurs within a bounded number of scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Weak (Peak quotient)
open Current.Twist.Row.Jump (annulus portionInner annulus_inner)

variable {β : Band} {i j : ℕ} {ξ H : ℝ} {l L B : ℕ}

theorem fast (hi : Peak β i) (hj : j ≤ i) :
    1 < 2 * ((↑(2^j:ℕ):ℝ) / (↑(2^i:ℕ):ℝ)) * (X β (2^i) / X β (2^j)) := by
  have hb := in_band β.property
  have h₀ := positive hb (2^j)
  have h₁ := hi j hj
  unfold quotient at h₁
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h₁
  rw [← mul_div_assoc (2:ℝ),div_mul_div_comm,one_lt_div (by positivity)]
  linarith only [h₁,show (0:ℝ) < ↑(2^i:ℕ) * X β (2^j) by positivity]

theorem large_radius (β : Band) (M i : ℕ) (h : X betaChi M < quotient β (2^i)) :
    M ≤ 2^i := by
  have hb := in_band β.property
  by_contra! hn
  have hm : X β (2^i) ≤ X betaChi M := (mono hb hn.le).trans
    (Finset.sum_le_sum fun x _ => Threshold.free_twoPoint_mono hb.1.le hb.2 x)
  exact h.not_ge ((div_le_self (positive hb _).le
    (Nat.one_le_cast.mpr (one_le_pow₀ one_le_two))).trans hm)

theorem find_annulus (a : ℕ) :
    ∃ b : ℕ, ∃ R ≥ (0:ℝ), ∀ β : Band, ∀ i, Peak β i → R < quotient β (2^i) →
      ∃ j, j+a ≤ i ∧ i ≤ j+b ∧ annulus β (2^j) := by
  obtain ⟨M,_,h⟩ := Current.Twist.Row.Jump.select (H := 2^a) (one_le_pow₀ one_le_two)
    (show (0:ℝ) ≤ 2 by norm_num) (le_refl (0:ℝ))
  refine ⟨2*M,X betaChi M,(positive (show betaChi ∈ Set.Ioc 0 betaChi
    from ⟨betaChi_pos,le_rfl⟩) M).le,fun β i hi hR => ?_⟩
  obtain ⟨j,hj,hm,hh⟩ := h β (in_band β.property) (2^i) (large_radius β M i hR)
  have h₁ : j+a ≤ i := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
    rwa [pow_add,mul_comm]
  have h₂ : i ≤ j+2*M := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
    rw [pow_add,mul_comm]
    exact hm.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2*M)).le)
  exact ⟨j,h₁,h₂,(hh.resolve_left (fast hi (by omega : j ≤ i)).not_ge).1⟩

theorem nearby_of_annulus (a₀ : ℕ)
    (h : ∀ b : ℕ, ∃ R : ℝ, ∀ β : Band, ∀ i, Peak β i → R < quotient β (2^i) →
      ∀ j, j+a₀ ≤ i → i ≤ j+b → annulus β (2^j) →
      ∀ᶠ N in atTop, PairLabel β ξ H N (2^i) (2^j) l L B) : Nearby portionInner ξ H l L B := by
  intro a
  obtain ⟨b,R,hR,hb⟩ := find_annulus (max a a₀)
  obtain ⟨T,hT⟩ := h b
  refine ⟨b,max R T,hR.trans (le_max_left ..),fun β i hi hq => ?_⟩
  obtain ⟨j,hj,hij,ha⟩ := hb β i hi ((le_max_left ..).trans_lt hq)
  exact ⟨j,by omega,hij,annulus_inner (one_le_pow₀ one_le_two) ha,
    hT β i hi ((le_max_right ..).trans_lt hq) j (by omega) hij ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
