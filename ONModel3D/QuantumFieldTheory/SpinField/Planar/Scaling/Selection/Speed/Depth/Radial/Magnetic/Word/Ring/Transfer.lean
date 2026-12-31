module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Score

/-! On the true output law, the inner expectation gives the
same pairing as the removed-center experiment. In particular
conditional centering survives every choice of the fresh noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word pair root word_measurable)
open Meet.Separation (origin history remote measurable_history measurable_remote)
open MeasureTheory ProbabilityTheory
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} (K : Site → Word H r → Law A) (q : Measure (Site → H))

open Reference (Letters entries)
variable [IsProbabilityMeasure q] (z : Letters A) (hz : (pair K q).map Prod.snd = z.toMeasure)
    (b : Law A)

include hz

theorem output_prefix (hn : n ≤ N) (F : Word A n → ℝ) :
    ∑ y, entries z (box n) y * F y =
      ∑ w, origin q w * ∑ y, (transition K (extract hn w)).mass y * F y := by
  rw [output K q z hz,← history_sum K q hn (fun _ y => F y)]
  exact (history_sum K q (le_refl n) (fun _ y => F y)).symm

theorem centered_score (hp : p ≤ n) (hn : n ≤ N) (F : Word A n → ℝ)
    (hF : ∀ g : Outside A p n → ℝ, ∑ y, entries z (box n) y * (F y * g (extra p y)) = 0)
    (g : Word A n → ℝ) :
    ∑ t, distribution (hide b p K) q (combine p r) n N t *
      (inside K p F t.1 t.2.1 * g t.1) = 0 := by
  have hh := hF (smear b p g)
  rw [output_prefix K q z hz hn] at hh
  rw [panel_sum (hide b p K) q hp hn (le_refl _)]
  refine Eq.trans (sum_congr rfl fun w _ => ?_) hh
  exact congrArg (origin q w * ·) (score_sum K b hp (extract hn w) F g)

theorem tested (hp : p ≤ n) (hn : n ≤ N) (F : Word A n → ℝ)
    (G : Outside A p N → ℝ) :
    ∑ t, distribution (hide b p K) q (combine p r) n N t *
      (inside K p F t.1 t.2.1 * beyond K G t.1 t.2.2.2) =
    ∑ y, entries z (box N) y * (F (extract hn y) * G (extra p y)) := by
  rw [panel_sum (hide b p K) q hp hn (le_refl _),output K q z hz]
  refine sum_congr rfl fun w _ => congrArg (origin q w * ·) ?_
  let g := fun y => beyond K G y (extra n w)
  refine (score_sum K b hp (extract hn w) F g).trans ?_
  have h (y : Word A n) : smear b p g (extra p y) = g y := by
    simp only [smear,g,beyond_eq,Law.mean_const]
  rw [split_transition K hn]
  refine sum_congr rfl fun y _ => ?_
  rw [h]
  dsimp only [g,beyond,Law.mean]
  simp only [extract_glue,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
