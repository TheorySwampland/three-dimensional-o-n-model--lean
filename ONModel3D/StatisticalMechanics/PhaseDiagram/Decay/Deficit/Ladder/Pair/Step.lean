module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Flux

/-! The loss evaluated on a pair of corrected tables and the mixed remainder evaluated on
the full set of slots. The identity keeps the exact third-order centering throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record sign)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K) (a b : Entry V)

/-- The part removed by the screening, with the centre after the report. -/
def lossSeries : Series (Joint a b) ℝ :=
  corrected Table.Partition.Pure
    (moments (T.mean (k.val+1) ξ) (fun _ => 1) (slots Q a b))
    (moments (T.lost k ξ) (fun _ => 1) (slots Q a b))

/-- The mixed remainder with all slots available for restriction. -/
def mixedSeries (v : Ω → ℝ) : Series (Joint a b) ℝ :=
  let Γ := T.pairSeries Q k ξ a b
  let H := T.heatSeries Q k ξ a b
  let B := T.replySeries Q k ξ a b (T.signal k ξ)
  let D := T.replySeries Q k ξ a b v
  let θ := T.strength k ξ
  let σ := T.mean k.val ξ v
  T.double Table.Partition.Pure (fun _ => 1) (slots Q a b) (k.val+1) ξ + T.lossSeries Q k ξ a b -
    Γ - const θ * H + Pair.flux Table.Partition.Pure B Γ H - Pair.extra Table.Partition.Pure θ σ D Γ

variable {Q}

/-- The multiplicative update acts on both corrected tables even in the part which is lost
at this step. -/
theorem lossSeries_univ (hQ : ∀ x, Tame μ (Q x)) :
    T.lossSeries Q k ξ a b univ = T.lossTable Q k ξ a b := by
  let f := slots Q a b
  let E := T.mean (k.val+1) ξ
  let D : Ω → ℝ := fun ω => T.shadow k.val ξ ω * (1 + sign (ξ k) * T.raw k ξ ω) -
    T.shadow (k.val+1) ξ ω
  have hD : Integrable D μ := (((Tame.const 1).add ((Tame.const _).mul (T.tame_raw k ξ))).integrable
    (T.shadow_integrable k.val ξ)).sub (T.shadow_integrable (k.val+1) ξ)
  let κ : Series (Joint a b) ℝ := cut Table.Partition.Pure (cumul E f)
  let c := expo (-κ)
  let I : Finset (Finset (Joint a b)) := univ.powerset
  have h1 (ω : Ω) : T.reading Q (k.val+1) ξ a ω * T.reading Q (k.val+1) ξ b ω =
      ∑ S ∈ I, c S * ∏ i ∈ univ \ S, f i ω := by
    rw [reading, reading, third_mul_third, wick, mul_comm]
    exact Series.mul_apply _ _ _
  have h2 : moments E (fun _ => 1) f = moment E f := by
    ext B
    simp only [moments, moment, one_mul]
  have h3 : T.lossSeries Q k ξ a b univ = ∑ S ∈ I, c S * T.lost k ξ
      (fun ω => ∏ i ∈ univ \ S, f i ω) := by
    change (corrected Table.Partition.Pure (moments E (fun _ => 1) f)
      (moments (T.lost k ξ) (fun _ => 1) f)) univ = _
    rw [corrected, h2, Series.mul_apply]
    refine sum_congr rfl fun S _ => ?_
    simp only [moments, one_mul]
    rfl
  have h4 : (fun ω => D ω * (T.reading Q (k.val+1) ξ a ω * T.reading Q (k.val+1) ξ b ω)) =
      fun ω => ∑ S ∈ I, c S * (D ω * ∏ i ∈ univ \ S, f i ω) := by
    funext ω
    rw [h1, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [h3, lossTable, lost]
  change _ = (∫ ω, D ω * _ ∂μ) / _
  rw [h4, integral_finsetSum _ fun S _ =>
    ((Tame.prod (univ \ S) (tame_slots a b hQ)).integrable hD).const_mul (c S), sum_div]
  exact sum_congr rfl fun S _ => by rw [integral_const_mul, mul_div_assoc]; rfl

theorem mixedSeries_univ (hQ : ∀ x, Tame μ (Q x)) (v : Ω → ℝ) :
    T.mixedSeries Q k ξ a b v univ = T.mixedTable Q k ξ a b v := by
  have h1 : T.double Table.Partition.Pure (fun _ => 1) (slots Q a b) (k.val+1) ξ univ =
      T.pairTable Q (k.val+1) ξ a b := T.double_univ _ ξ hQ a.2 b.2
  simp only [mixedSeries, Series.sub_apply, Series.add_apply, const_mul_apply, h1,
    T.lossSeries_univ k ξ a b hQ, T.pairSeries_univ k ξ a b hQ, mixedTable, fluxTable,
    extraTable, rest, heatSeries_univ, strength, kick]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
