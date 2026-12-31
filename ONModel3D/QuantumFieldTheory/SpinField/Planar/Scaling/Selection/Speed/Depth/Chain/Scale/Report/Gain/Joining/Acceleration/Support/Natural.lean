module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Transport

/-! Independent measurable maps on distinct source spaces
commute with the diagonal construction of a tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Function
open Letter.Period.Magnetic (N)
variable {n : ℕ}
variable {α β : Fin n → Type} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (a : ∀ i, α i) (f : ∀ i, α i → β i) (hf : ∀ i, Measurable (f i))

def send (x : ∀ i, α i) (i : Fin n) : β i := f i (x i)

theorem measurable_send (hf : ∀ i, Measurable (f i)) : Measurable (send f) :=
  measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)

theorem fill_send (i : Fin n) (μ : N (α i)) :
    fill (send f a) i (N.reindex (f i) (hf i) μ) =
      N.reindex (send f) (measurable_send f hf) (fill a i μ) := by
  apply N.ext
  intro u
  simp only [fill,N.eval_reindex]
  apply congrArg (N.eval _ μ)
  refine Table.ext fun y => ?_
  simp only [N.pre_apply]
  apply congrArg u
  funext j
  by_cases he : j = i
  · subst j
    simp only [update_self,send]
  simp only [update_of_ne he,send]

theorem tensor_send (x : ∀ i, N (α i)) :
    tensor (send f a) (fun i => N.reindex (f i) (hf i) (x i)) =
      N.reindex (send f) (measurable_send f hf) (tensor a x) := by
  change N.reindex diagonal measurable_diagonal
    (N.tuple (fun i => fill (send f a) i (N.reindex (f i) (hf i) (x i)))) =
      N.reindex _ _ (N.reindex diagonal measurable_diagonal
        (N.tuple (fun i => fill a i (x i))))
  simp only [fill_send a f hf]
  rw [tuple_post (send f) (measurable_send f hf) (fun i => fill a i (x i))]
  apply N.ext
  intro u
  simp only [N.eval_reindex]
  exact congrArg (N.eval _ _) (Table.ext fun _ => rfl)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
