module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition

/-! A common separation factor controls the exchange denominator
and the auxiliary dipoles, uniformly in both labelled remote sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)
open NearLeg.Mirror (tip)

variable {ν : State}

theorem prepare (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) (hK : 1 ≤ K) :
    ∃ M : ℕ, 0 < M ∧
      (∀ s : ℕ, 0 < s → 2 * K ^ 2 * Threshold.axial ν (M * s) ≤ Threshold.axial ν s) ∧
      Prepared ρ ν K M := by
  obtain ⟨ε,hε,hε',hpad⟩ := NearLeg.Label.pad_lower hν 3
  have hE : 0 < max (2 * K ^ 2) ε⁻¹ := (inv_pos.mpr hε).trans_le (le_max_right ..)
  obtain ⟨M,hM,hdrop⟩ := Qualification.fixed_axial_drop hν hE
  refine ⟨M,hM,fun s hs => ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Threshold.axial_nonneg hν _)).trans (hdrop s hs)
  intro i j k x t u v y z w m L g h hk hb hw
  have hW := mul_nonneg (zero_le_one.trans hK) (mass_pos hν j).le
  refine g.location.estimate hν hb hW (fun q hq => h.upper q (g.inside q hq)) ?_ hε' ?_ hpad
  · intro q hq a
    have hd : (2 : ℝ)^k ≤ dist (tip (2^k) a q) q := by
      rw [NearLeg.Mirror.tip_dist, Nat.cast_pow, Nat.cast_two]
    have hr := g.inside q (.inr ⟨q,hq,.inl rfl⟩)
    exact (h.one q hr k hk _ hd).trans
      ((mul_le_mul_of_nonneg_left hw hW).trans_eq (mul_comm ..))
  · exact (inv_mul_le_iff₀ hε).mp ((mul_le_mul_of_nonneg_right
      (le_max_right ..) (Threshold.axial_nonneg hν _)).trans (hdrop _ (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
