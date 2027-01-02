module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Bare

/-! Compression to the physical rows commutes with the finite transpose. It recovers precisely the coordinate order used by the unadjusted far reply. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network
open Network.Flow (Frame Wide)
open scoped Classical

variable {κ : Type} [Fintype κ]

omit [Fintype κ] in
theorem inject_single (j : κ) :
    inject (Pi.single j 1) = Pi.single (Sum.inl j : κ ⊕ Fin 1) 1 := by
  funext i
  rw [inject_val]
  cases i with
  | inl k => simp [Pi.single_apply]
  | inr k => simp

theorem top_entry (A : ((κ ⊕ Fin 1) → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ) (i j : κ) :
    Flow.entry i j (top.comp (A.comp inject)) = Flow.entry (.inl i) (.inl j) A := by
  change A (inject (Pi.single j 1)) (.inl i) = _
  rw [Flow.entry_apply]
  refine congrArg (fun y => A y (.inl i)) ?_
  rw [inject_single]
  funext k
  by_cases hk : k = Sum.inl j <;> simp [hk]

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {o : F.Tables}

theorem compressed (K : F.Quantity o ((κ ⊕ Fin 1) × (κ ⊕ Fin 1)))
    (u : Wide) (T : F.Tables) :
    sampled (K.pull (fun q : κ × κ => (.inl q.2,.inl q.1)) .of_discrete) u T =
      top.comp ((transpose (sampled K u T)).comp inject) := by
  refine Flow.matrix_ext fun i j => ?_
  rw [sampled_entry,top_entry,transpose_entry,sampled_entry]
  exact one_mul _

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem bottom_entry (A : ((κ ⊕ Fin 1) → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ)
    (i : κ) (x : Fin 1 → ℝ) :
    A (vacuum x) (.inl i) = Flow.entry (.inl i) (.inr 0) A * x 0 := by
  rw [Flow.apply_eq_sum,vacuum_val,Fintype.sum_sum_type]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
