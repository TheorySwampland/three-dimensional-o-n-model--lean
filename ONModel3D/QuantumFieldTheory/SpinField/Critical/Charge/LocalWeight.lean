module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.WeightedLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ChordGraph
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.AxisCovariance

/-! Carry two positive tests under arbitrary positive log-concave
projection factors to the same finite easy-plane model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Multi StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]
    {g : T → Transverse i j → ℝ} {F G : (T → Spin N) → ℝ}

theorem chord_weight_integral (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (hg : IsChargeWeight i j g) (c : T → Chord (Transverse i j)) (w v : T → Profile)
    (he : ∀ t, ∀ u : unitInterval,
      (v t).val u.val = (w t).val u.val * g t ((c t).point u).val)
    (hF : Continuous F) :
    (∫ ω, F (alongSpin h c ω) * chargeWeight β π i j g (alongSpin h c ω) ∂productLaw w) =
      Real.exp (offset β π c) * (chordGraph hβ π c).raw v (fun ω => F (alongSpin h c ω)) := by
  let A := fun t (u : unitInterval) => g t ((c t).point u).val
  have hc (t) : Continuous (A t) :=
    (hg.continuousOn t).comp_continuous (continuous_subtypeVal.comp (c t).continuous_point)
      (fun u => ((c t).point u).property)
  have hp (t u) : 0 ≤ A t u := (hg.positive _ _ ((c t).point u).property).le
  have hf : Continuous (fun ω => F (alongSpin h c ω) * (chordGraph hβ π c).weight ω) :=
    (hF.comp (continuous_alongSpin h c)).mul (chordGraph hβ π c).continuous_weight
  rw [EasyPlane.raw,integral_productLaw_mul w v A hc hp he hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [chargeWeight,weight_alongSpin h hβ,A]
  simp only [alongSpin,chordSpin,spinProj_joinSpin]
  ring

theorem localize_weighted [Nontrivial (Transverse i j)] (h : i ≠ j) (hβ : 0 ≤ β)
    (π : Site →+ T) (hg : IsChargeWeight i j g) (hF : Continuous F) (hG : Continuous G)
    (hp : 0 < chargeMean β π i j g F) (hq : 0 < chargeMean β π i j g G) :
    ∃ (c : T → Chord (Transverse i j)) (v : T → Profile),
      (0 < (chordGraph hβ π c).raw v (fun ω => F (alongSpin h c ω))) ∧
      (0 < (chordGraph hβ π c).raw v (fun ω => G (alongSpin h c ω))) := by
  rw [chargeMean,div_pos_iff_of_pos_right (hg.partition_pos β π)] at hp hq
  have hw := hg.continuous_weight β π
  obtain ⟨c,w,hp',hq'⟩ := localize_spin h (hF.mul hw) (hG.mul hw) hp hq
  choose v he using fun t => weighted_profile hg t (c t) (w t)
  simp only [Pi.mul_apply] at hp' hq'
  rw [chord_weight_integral h hβ π hg c w v he hF] at hp'
  rw [chord_weight_integral h hβ π hg c w v he hG] at hq'
  exact ⟨c,v,pos_of_mul_pos_right hp' (Real.exp_pos _).le,
    pos_of_mul_pos_right hq' (Real.exp_pos _).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
