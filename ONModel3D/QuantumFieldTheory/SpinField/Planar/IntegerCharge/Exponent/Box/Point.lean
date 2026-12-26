module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Moment

/-! Sum the marked comparison over the patch before averaging the
two near endpoints. The finite-volume error and the cubic estimate
each use half the allowed error after division by the box density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling.Collision Split Triple MeasureTheory
open Fusion (Slope)

variable {ν : State} {K δ D ε : ℝ}

theorem point (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν)
    (hK : 1 ≤ K) (hδ : 0 < δ) (_hD : 0 < D) (hε : 0 < ε) :
    ∃ F : ℝ, 0 < F ∧ ∀ {i : ℕ} {P Q Y : Finset Site},
      Panel ρ ν K δ D i P Q Y → Line ρ ν K (2*D) F ε i P Q Y := by
  obtain ⟨C,hC,hc⟩ := Triple.bound ρ hν K hK δ hδ
  have hd : 0 < Fusion.B ν 1 / K :=
    div_pos (Qualification.amplitude_pos hν _) (zero_lt_one.trans_le hK)
  obtain ⟨F,hF,hf⟩ := Fusion.Estimate.first_bound_at ρ (by positivity : 0 < 12*C)
    hd (by positivity : 0 < ε/4)
  refine ⟨2*F,by positivity,?_⟩
  intro i P Q Y hp u hu v hv j x t L h
  obtain ⟨ha,hy⟩ := hp.2.2.2 u hu v hv
  have hY : 0 < (Y.card : ℝ) := (mul_pos hδ (vol_pos i)).trans_le hp.2.2.1
  have hI := amp_pos hν i
  have hs := vol_pos i
  have hL := h.pos
  let e := (ε/4 * vol i * amp ν i * L) / Y.card
  have he : (Y.card : ℝ) * e = ε/4 * vol i * amp ν i * L :=
    mul_div_cancel₀ _ hY.ne'
  obtain ⟨Ω,inst,μ,fin,w,hm,hw,hgrid⟩ :=
    Mark.exposure ρ hν x t u v Y (2^i) _ (by positivity) (hc h ha) e (by unfold e; positivity)
  have hl : Fusion.B ν 1 / K ≤ ((2^i : ℕ) : ℝ)^ρ.val * amp ν i := by
    rw [Nat.cast_pow,Nat.cast_two]
    exact Record.floor hν hK h.record
  have hg : NearLeg.MarkedLaw μ w Y 3 (2^i) ρ.val
      (max (12*C * L * (((2^i : ℕ) : ℝ)^ρ.val * amp ν i)^3) (U ν x t u v)) := by
    rw [Nat.cast_pow,Nat.cast_two,mul_assoc 12,mul_assoc 12]
    exact hgrid
  have ht := hf (by positivity) ha.near hL hI hl hm hg
  rw [Nat.cast_pow,Nat.cast_two] at ht
  change _ ≤ vol i * amp ν i * (F * U ν x t u v + ε/4 * L) at ht
  have hsum := Finset.sum_le_sum (s := Y) fun y hmem =>
    (hy h y hmem).trans (add_le_add_left (hw y hmem) _)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, he, ← Finset.mul_sum] at hsum
  apply le_of_mul_le_mul_left _ (mass_pos hν i)
  rw [← mul_assoc, mul_comm (mass ν i) (rate ν i), rate_mul hν]
  linarith only [hsum,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
