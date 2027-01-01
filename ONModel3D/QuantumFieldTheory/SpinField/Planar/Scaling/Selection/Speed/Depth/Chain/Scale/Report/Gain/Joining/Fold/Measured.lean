module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Frame

/-! On one fixed width the projected outer column conjugates the
actual step to the analytic stationary period in the drift ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {β v : Flow.Wide} {z : Table.Map F.Tone}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {p : Family ℕ X (Table.Map F.Tone)}
    {u : Family ℕ X X} {U : Family ℕ X (X →L[ℝ] ι → ℝ)}
    {a : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))}


variable {m : FormalMultilinearSeries ℝ (Table.Map F.Tone)
    ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ))}

set_option maxHeartbeats 1600000 in
theorem measure_period (data : s.PeriodData)
    (hm : HasFPowerSeriesAt (s.equationAt β).period m (F.slice o β.width))
    (D : X ≃L[ℝ] (Fin r → ℝ)) (hw : PositiveScale l w) (hd : d =O[l] w)
    (hu : BoundedCoeff l u) (h₀ : ∀ n, origin (u n) = d n)
    (h₁ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0))
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 (F.slice o β.width)))
    (ha : Evaluates l w p (s.rates β) a)
    (hQ : Evaluates l w (derivative u) (period_power F.long) Q)
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1)))
    (hU₀ : Tendsto (fun n => origin (U n)) l (𝓝 (data.column.comp D.toContinuousLinearMap)))
    (hr : Modulo l w u U (gather_update level_operator_norm update_summable a U Q)) :
    let R := outer_response data.project U
    BoundedCoeff l R ∧ Modulo l w u (R ⋄ (identity ℕ X X + derivative u))
      ((identity ℕ X (Fin r → ℝ) + atTable m (F.slice o β.width) p) ⋄ R) := by
  obtain ⟨_,hR,hR',hs,⟨e⟩⟩ := frame_sample (e := s.equationAt β) data
    (le_refl β.val) rfl rfl rfl rfl (fun x => by
      rw [Flow.Frame.widen,Table.relax_self]
      rfl) D hw hd hu h₀ h₁ hp ho ha hQ hU hU' ht hU₀ hr
  have he : (fun n => origin (u n)) = d := funext h₀
  exact ⟨hR,(s.equationAt β).measured e hm hp ho hw (he.symm ▸ hd) hu hR hR' (he.symm ▸ hs)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
