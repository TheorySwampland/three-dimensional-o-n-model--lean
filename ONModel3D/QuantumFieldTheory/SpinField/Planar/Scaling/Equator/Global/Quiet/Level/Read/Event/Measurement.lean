module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An operation in the measured end never increases the expected
gain. Purification makes both conditional entropies concave on the
same algebra even when the measured end is the whole exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event

open Filter Set Mix Corner.Linear
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q F X : VonNeumannAlgebra H} {Ω x y : H} {p q K : ℝ} {Y : H →L[ℂ] H}

theorem weighted (h : BinaryMix (join P Q.commutant) p q x y Ω)
    (hf : Factor F) (hpq : P ≤ Q) (hd : Apart F Q) :
    p * gain F P Q x + q * gain F P Q y ≤ gain F P Q Ω := by
  have hm : F ≤ join P Q.commutant := le_trans hd (le_join_right _ _)
  have h₁ := concave (h.mono (join_le.mpr ⟨hm,le_join_left ..⟩)) hf (hd.mono le_rfl hpq)
  have hc : cap Q F ≤ Q.commutant := anti (le_join_left Q F)
  have h₂ := concave (h.mono (join_le.mpr ⟨hm,hc.trans (le_join_right ..)⟩)) hf
    (cap_apart Q F).symm
  rw [gain_unit h.first,gain_unit h.second,gain_unit h.unit]
  linarith only [h₁,h₂,hf.purification h.unit hd.symm,
    congrArg (p * ·) (hf.purification h.first hd.symm),
    congrArg (q * ·) (hf.purification h.second hd.symm)]

private theorem strict (hΩ : ‖Ω‖ = 1) (hp : Y ∈ P.commutant) (hq : Y ∈ Q)
    (hf : Factor F) (hpq : P ≤ Q) (hd : Apart F Q) (hK : ‖Y‖^2 < K) :
    gain F P Q (Y Ω) ≤ K * gain F P Q Ω := by
  have hK' := (sq_nonneg _).trans_lt hK
  by_cases hz : Y Ω = 0
  · rw [hz,gain_zero]
    exact mul_nonneg hK'.le (gain_nonneg hf hpq hd Ω)
  let M := join P Q.commutant
  have hY : Y ∈ M.commutant := by
    rw [show M = join P Q.commutant from rfl,commutant_join,VonNeumannAlgebra.commutant_commutant]
    exact ⟨hp,hq⟩
  let Z := (‖Y Ω‖:ℂ)⁻¹ • Y
  have hZ : Z ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
  have h₀ := norm_pos_iff.mpr hz
  have hl : ‖Y Ω‖^2 < K := lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _)
    ((Y.le_opNorm Ω).trans_eq (by rw [hΩ,mul_one])) 2) hK
  have hs : ‖Y Ω‖^2/K * ‖Z‖^2 ≤ 1 := by
    dsimp only [Z]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h₀.le]
    field_simp
    exact hK.le
  obtain ⟨y,h⟩ := split_vacuum hΩ hZ (show ‖Z Ω‖ = 1 from norm_direction hz)
    (div_pos (sq_pos_of_pos h₀) hK') ((div_lt_one hK').mpr hl) hs
  have hb := (le_add_of_nonneg_right
    (mul_nonneg h.right.le (gain_nonneg hf hpq hd y))).trans (weighted h hf hpq hd)
  have he : gain F P Q (Y Ω) = ‖Y Ω‖^2 * gain F P Q (Z Ω) := by
    rw [gain_unit h.first,gain,value,value,mul_sub]
    rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ hK'] at hb
  rw [he,mul_comm K]
  exact hb

theorem gain_le (hΩ : ‖Ω‖ = 1) (hp : Y ∈ P.commutant) (hq : Y ∈ Q)
    (hf : Factor F) (hpq : P ≤ Q) (hd : Apart F Q) :
    gain F P Q (Y Ω) ≤ ‖Y‖^2 * gain F P Q Ω := by
  have ht : Tendsto (fun K : ℝ => K) (𝓝[>] (‖Y‖^2)) (𝓝 (‖Y‖^2)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ht.mul_const (gain F P Q Ω))
  filter_upwards [self_mem_nhdsWithin] with K hK
  exact strict hΩ hp hq hf hpq hd hK

theorem charge_le (hΩ : ‖Ω‖ = 1) (hp : Y ∈ P.commutant) (hq : Y ∈ Q)
    (hpq : P ≤ Q) (hd : Apart Q X) :
    ENNReal.ofReal (‖Y Ω‖^2) * chargeAt (direction (Y Ω)) P Q X ≤
      ENNReal.ofReal (‖Y‖^2) * chargeAt Ω P Q X := by
  rw [chargeAt]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun F => iSup_le fun hf => iSup_le fun hF => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (change_le hf hF Ω P Q) zero_le)
  rw [change,change,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h := gain_le hΩ hp hq hf hpq (hd.symm.mono hF le_rfl)
  rwa [gain_unit hΩ,gain,value,value,← mul_sub] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event
end
