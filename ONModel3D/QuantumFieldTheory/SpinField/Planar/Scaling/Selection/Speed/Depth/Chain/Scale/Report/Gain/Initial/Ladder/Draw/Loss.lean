module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Decoder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Channel.Bin
import Mathlib.Tactic.Ring

/-! The reconstruction loss on one tile is integrable in the spins.
Changing the law of a letter costs at most its total variation in
the convention without a factor of one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory StatisticalMechanics.FixedCenter.Five
open Recovery.Letter (Sensor)
open Recovery.Letter.Channel (Decoder)
open Recovery.Letter.Quantize (weight integrable_weight)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {A E I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [Fintype I] {π : Measure E} [IsProbabilityMeasure π]
    (D : Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume))
local notation "Y" => (I × Fin 2 → ℝ)

theorem loss_integrable {c : Site} {L : ℕ} (P : Sensor A c L) (i : Site)
    {F : Ω → E → Y} (hF : Measurable (Function.uncurry F))
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (fun σ => loss D (P.read σ i) (F σ)) μ := by
  have ht : Integrable (fun q : (Ω × E) × Y => Heat.pdf 1 (Function.uncurry F q.1) q.2)
      ((μ.prod π).prod volume) := by
    simpa only [one_mul] using Heat.integrable_posterior_density (μ.prod π) hF one_pos
      (f := fun _ => 1) measurable_const (integrable_const _)
  have hp := (measurePreserving_prodAssoc μ π (volume : Measure Y)).symm _
  have hy : Measurable fun u : A × Ω => (P.read u.2 i).mass u.1 :=
    measurable_from_prod_countable_right fun w => P.measurable i w
  have hf := hy.comp ((D.measurable.comp (measurable_snd (α := Ω))).prodMk measurable_fst)
  have hi := (D.integrable.comp_snd μ).mul_bdd hf.aestronglyMeasurable (c := 1)
    (.of_forall fun q => (Real.norm_of_nonneg ((P.read q.1 i).positive (D.word q.2)).le).le.trans
      ((P.read q.1 i).le_one _))
  exact (hi.sub (hp.integrable_comp_of_integrable ht)).abs.integral_prod_left

theorem loss_max (p : Law A) {F : E → Y} (hF : Measurable F) : loss D p F ≤ 2 := by
  have hi := (filled_integrable D p.mass).abs
  have hj := (integrable_weight π hF).abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hi.add hj) (.of_forall fun _ => abs_sub _ _)).trans_eq ?_
  rw [integral_add' hi hj,filled_total D p,weight_total hF,one_add_one_eq_two]

theorem loss_change (p q : Law A) {F : E → Y} (hF : Measurable F) :
    loss D p F ≤ loss D q F + ∑ w, |p.mass w - q.mass w| := by
  let u := fun w => p.mass w - q.mass w
  have hi := ((filled_integrable D q.mass).sub (integrable_weight π hF)).abs
  have hj := (D.fill_integrable u).abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hi.add hj) (.of_forall fun x => ?_)).trans_eq ?_
  · change |D.weight x * p.mass (D.word x) - Recovery.Letter.Quantize.weight F x| ≤
      |D.weight x * q.mass (D.word x) - Recovery.Letter.Quantize.weight F x| + |D.weight x * u (D.word x)|
    rw [show D.weight x * p.mass (D.word x) - Recovery.Letter.Quantize.weight F x =
        D.weight x * q.mass (D.word x) - Recovery.Letter.Quantize.weight F x + D.weight x * u (D.word x) by
      unfold u
      ring]
    exact abs_add_le _ _
  rw [integral_add' hi hj,D.integral_fill_abs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end
