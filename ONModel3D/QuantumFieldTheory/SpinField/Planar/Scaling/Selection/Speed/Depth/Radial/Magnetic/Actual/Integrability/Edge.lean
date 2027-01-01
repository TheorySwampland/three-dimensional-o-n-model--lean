module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column

/-! The local posterior identity needs only two neighboring
indices in the inversion interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Window
open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {l : Filter ℕ} {n : ℕ → ℕ} {w J : ℕ → ℝ} {D D' : Detector A X}
    {u : ℕ → ℤ → Row B X} {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {a : ℕ → ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}

theorem edge (h : Label.Exact l n (Row.base Z₀ u D') r)
    (hr : Compare.Response l n (Row.base Z₀ u D') B.mass (B.cylinders.operator D) r)
    (i : Position l a) :
    ∀ᶠ s in l, (i.val s).natAbs ≤ n s → (i.val s+1).natAbs ≤ n s →
      Kernel.functional (layer (r s)) (i.val s) =
      (u s (i.val s)).terms.comp (direction r i.val s) := by
  filter_upwards [h,hr.tangent] with s hs ht hi hi'
  have hz (j : ℤ) : layer (r s) j 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [layer_apply,hr.zero]
    rfl
  have hpair : Orbit.pair (layer (r s)) (i.val s) = adjacent (r s) (i.val s) := by
    funext k
    apply ContinuousMultilinearMap.ext
    intro _
    rfl
  refine posterior (T := (u s (i.val s)).forward D') (Z₀ s (i.val s)).law_one
    (Z₀ s (i.val s+1)).law_one (i.val s) hz (ht _ hi') ?_
  intro k v
  rw [hpair]
  exact hs _ hi hi' k v


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
