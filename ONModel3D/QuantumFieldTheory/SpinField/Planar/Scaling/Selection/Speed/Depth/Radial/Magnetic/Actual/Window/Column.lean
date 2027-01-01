module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Moving

/-! On the interior of the common window, the varying dual
column is the local law series evaluated at the varying detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {l : Filter ℕ} {n : ℕ → ℕ} {w J : ℕ → ℝ} {D D' : Detector A X}
    {u : ℕ → ℤ → Row B X} {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {a : ℕ → ℝ}

def direction (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (i : ℕ → ℤ) (s : ℕ) := Kernel.variation (layer (r s)) (i s)

theorem direction_zero (h : ∀ s, r s 0 = 0) (i : ℕ → ℤ) (s : ℕ) :
    direction r i s 0 = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  change (r s 0 v (i s)).1 = 0
  rw [h]
  rfl

theorem direction_jet (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (i : ℕ → ℤ) (m : ℕ) (y : ℕ → X) (s : ℕ) :
    jet (direction r i) m y s = (jet r m y s (i s)).1 := by
  rw [← layer_jet r m y s i]
  exact Green.observe_jet (fun _ => ContinuousLinearMap.fst ℝ X (E →L[ℝ] ℝ))
    (fun s => layer (r s) (i s)) m y s

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}

theorem column (h : Label.Exact l n (Row.base Z₀ u D') r)
    (hr : Compare.Response l n (Row.base Z₀ u D') B.mass (B.cylinders.operator D) r)
    (ha : PositiveScale l a) (hn : Large l a n) (i : Position l a) :
    ∀ᶠ s in l, Kernel.functional (layer (r s)) (i.val s) =
      (u s (i.val s)).terms.comp (direction r i.val s) := by
  filter_upwards [h,hr.tangent,hn.inside ha i,hn.inside ha (i.next ha)] with s hs ht hi hi'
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
