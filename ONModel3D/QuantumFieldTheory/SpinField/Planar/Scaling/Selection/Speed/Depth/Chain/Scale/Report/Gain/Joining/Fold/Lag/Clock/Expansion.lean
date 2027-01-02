module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Analytic

/-! Build one full discounted sequence for the measured two-time arms. Only the Gram inverse varies with the lag of this sequence. Its advance controls the product in the drift ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Asymptotics Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Move Ordinary
open scoped Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))} {d : ℕ → X} {v : Family ℕ X X}
    {p : Family ℕ X (Table.Map F.Tone)}
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {r₀ : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Ladder ι)}

set_option maxHeartbeats 3200000
set_option maxRecDepth 6200

theorem expansion (m : Motion l w J (2*F.long) R d v)
    (hp : F.Paid N F.bound) (hfit : Flow.Fit F) (hperiod : 8 < F.period)
    (hr : HasFPowerSeriesAt (B.rates u) r₀ (F.slice o u.width))
    (hb : BoundedCoeff l p) (ht : Translates l w d p (fun s => p (s+1)))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (he : ∀ n M : ℕ, ∀ᶠ b in atTop, ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (i : ι),
      |U 0 s n (fun _ => x) y i - actualArms B u R p U (depth w b) s n x y i| ≤
        A * ‖w s ^ M * ‖x‖ ^ n‖ * ‖y‖) :
    ∃ D P, Encodes (2*F.long) D P ∧ BoundedCoeff l P ∧
      Modulo l w v P (Move.read (Fold.advance (2*F.long)) P) ∧
      Modulo l w v (D 0) (atTable r₀ (F.slice o u.width) p) ∧
      Measured l w F.long (level_operator ι) D (lagCut w J U) := by
  obtain ⟨T⟩ := schedule hfit hperiod
  obtain ⟨a,ha⟩ := T.analytic o u
  obtain ⟨g,hg⟩ := T.inverse_analytic u B hp
  have hk := mul_ne_zero two_ne_zero F.long_pos
  obtain ⟨P,hP,hH,htr,hM,hL⟩ := m.stencil hk hb ht ho T.cap
  let H := Move.read (block (2*F.long) T.cap) P
  let A := atTable a (T.base o u) H
  let G := atTable g (T.base o u) H
  let D := fun i => Series.product (multiply B) A (lagCut w J (action R G) i)
  have hA : BoundedCoeff l A := (Evaluates.field ha hH hL m.positive.zero).bounded
  have hG : BoundedCoeff l G := (Evaluates.field hg hH hL m.positive.zero).bounded
  have hn := Contact.shifted m.positive m.common le_rfl
  have hs : Translates l w d G (fun s => G (s+1)) :=
    htr.analytic hg hH (bounded_reindex (Y := H) (σ := fun s : ℕ => s+1) hH hn) hL (hL.comp hn) m.positive m.speed
  obtain ⟨Q,hQ,hQ₀,_,hQ₁⟩ := m.encoded hk hG hs
  refine ⟨D,Series.product (lift (multiply B)) A Q,lift_encoded _ A hQ,
    Series.bounded _ hA hQ₀,lift_modulo _ hA hQ₁,?_,?_⟩
  · have hd : (fun s => origin (v s)) =O[l] w := by rw [funext m.base]; exact m.speed
    change Modulo l w v (Series.product (multiply B) A (lagCut w J (action R G) 0)) _
    rw [lagCut_zero,action_zero]
    exact T.aligned B u hp ha hg hr ho m.positive hd hb hH hL hM
  · refine measured_window m.positive fun n M => ?_
    filter_upwards [he n M] with b hb
    obtain ⟨C,hC,hc⟩ := hb
    refine ⟨C,hC,?_⟩
    filter_upwards [T.finite (U := U) B u m hp ha hg hP hL n b,hc] with s hu h x y i
    rw [lagCut_zero,← hu]
    exact h x y i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
