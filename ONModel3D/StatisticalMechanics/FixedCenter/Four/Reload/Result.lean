module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Variation
import Mathlib.Tactic

/-! The entropy of the resampled law, centerstep/stream.md, (6).
The expected number of marked edges is charged only once, under
the actual joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

theorem entropy (hd : Fill.Degree G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (ht : Tilt (G.law m Δ) ρ B) (a : ℝ) :
    Shift.Entropy (law G m Δ C R π ρ) (G.law m Δ)
      (B + (Fill.cost G.β * (1+C) + a) * (∫ z, count z ∂joint G m Δ C R π ρ) +
        Fintype.card E * Real.exp (-a)) := by
  intro F U hF hU hle
  obtain ⟨f,hm,he,hf⟩ := representative hF
  have he' : F =ᵐ[law G m Δ C R π ρ] f := (law_ac hd hC hκ hp ρ).ae_le he
  have h : U ≤ᵐ[law G m Δ C R π ρ] f := hle.trans he'.le
  have ho := out_preserving G m Δ C R π ρ
  have hi : Integrable (fun z => U (out G z)) (joint G m Δ C R π ρ) :=
    ho.integrable_comp_of_integrable hU
  have hg := (count_integrable hC hκ hp ht).const_mul (penalty G C a)
  have h1 : Measurable fun z : Sample N V E m => f (out G z) - penalty G C a * count z :=
    (hm.comp ho.measurable).sub (measurable_const.mul measurable_count)
  have h2 : (fun z => U (out G z) - penalty G C a * count z) ≤ᵐ[joint G m Δ C R π ρ]
      (fun z => f (out G z) - penalty G C a * count z) :=
    (ho.quasiMeasurePreserving.ae h).mono fun z hz => sub_le_sub_right hz _
  have hb := (ht.pullback (first_preserving G hC hκ hp)).variation h1
    (test hd hC hκ hp a hm hf) (hi.sub' hg) h2
  change (∫ z, U (out G z) - penalty G C a * count z ∂joint G m Δ C R π ρ) ≤ _ at hb
  rw [integral_sub hi hg, integral_const_mul] at hb
  rw [law, integral_map ho.aemeasurable hU.aestronglyMeasurable]
  unfold penalty at hb
  linarith only [hb]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
