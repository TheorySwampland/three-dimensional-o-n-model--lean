module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power

/-! Cancellation for the infinite sequence of moving column readings.
An analytic inverse at the base suffices even though the sequence
space need not be finite dimensional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ℕ} {w : ℕ → ℝ} {u : Family ℕ X X}
    {p : Family ℕ X V} {o : V} {S : V → E →L[ℝ] E}
    {A : Family ℕ X (E →L[ℝ] E)} {v v' : Family ℕ X E}

theorem cancel_evaluation (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o)) (hs : AnalyticAt ℝ S o)
    (hi : ∀ᶠ x in 𝓝 o, IsUnit (S x)) (ha : Evaluates l w p S A)
    (hv : BoundedCoeff l v) (hv' : BoundedCoeff l v')
    (he : Modulo l w u (Series.apply A v) (Series.apply A v')) :
    Modulo l w u v v' := by
  obtain ⟨e,he'⟩ := hi.self_of_nhds
  have ht : AnalyticAt ℝ Ring.inverse (S o) := he' ▸ analyticAt_inverse e
  obtain ⟨t,ht'⟩ := ht.comp hs
  have hT := Evaluates.field ht' hp ho hw.zero
  let B : Family ℕ X (E →L[ℝ] E) := fun i => substitute t o (p i)
  have hB : BoundedCoeff l B := hT.bounded
  have hmul : Close l w (B ⋄ A) (identity ℕ X E) := by
    refine (hT.compose ha hw.zero).close (Evaluates.constant (ContinuousLinearMap.id ℝ E))
      hp ho hw ?_
    filter_upwards [hi] with x hx
    exact Ring.inverse_mul_cancel _ hx
  have hc {q : Family ℕ X E} (hq : BoundedCoeff l q) :
      Close l w (Series.apply B (Series.apply A q)) q := by
    have hid : IsIdentity l (identity ℕ X E) := Eventually.of_forall fun _ _ _ => rfl
    exact (chain_apply B A q).symm.trans
      ((hmul.left (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hq).trans (hid.action q))
  exact ((hc hv).symm.modulo u).trans
    ((he.right (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hB).trans ((hc hv').modulo u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
