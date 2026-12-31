module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Finite

/-! The true finite-cylinder measurements need to enter the graph
only once. The family of repeated reports can be signed. We test
continuity one cylinder at a time at the attracting branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary

open Filter Reference
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel m A} {U : Reader A} {P : Table A}
    {M : SpinTest 2 → ℝ} {p : Seminorm ℝ (SpinTest 2)} {μ : FieldLaw 2}
    {Ω : ℕ → Type} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)] {T : ∀ n, Tilt (Ω n)}

variable {E : Type} [TopologicalSpace E]

theorem FiniteAt.of_orbit (L : Tilt.Calibration T p M) (ht : Translation (line M))
    (hg : Reference.Generates (line M) μ) (hr : Meet.Restart.Regular U)
    {f : E → E} {w v : E} (hv : Tendsto (fun n => f^[n] w) atTop (𝓝 v))
    (R : E → Table A) (hc : ∀ s a, ContinuousAt (fun z => R z s a) v)
    (k : ℕ) (h₀ : K.advance^[k] (U.initial μ) = R w)
    (he : ∀ n, K.advance (R (f^[n] w)) = R (f^[n+1] w)) :
    FiniteAt K U M (R v) := by
  refine .of_limit L ht hg hr fun s a => ?_
  have hu (n : ℕ) : K.advance^[n+k] (U.initial μ) = R (f^[n] w) := by
    rw [Function.iterate_add_apply,h₀]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,he]
  apply (tendsto_add_atTop_iff_nat k).mp
  exact ((hc s a).tendsto.comp hv).congr (fun n => by simp only [Function.comp_apply,hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Stationary
end
