module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Unit

/-! Read every available adjacent pair at once. Each cylinder coefficient uses the same local law and the same centered direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset Module Reference Meet Actual
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open Actual.Window FormalMultilinearSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {l : Filter ℕ} {n : ℕ → ℕ} {w J : ℕ → ℝ} {D D' : Detector A X}
    {u : ℕ → ℤ → Row B X} {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {a : ℕ → ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}

theorem edge (h : Label.Exact l n (Row.base Z₀ u D') r)
    (hr : Compare.Response l n (Row.base Z₀ u D') B.mass (B.cylinders.operator D) r) :
    ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ n s → (i+1).natAbs ≤ n s →
      Kernel.functional (layer (r s)) i = (u s i).terms.comp (direction r (fun _ => i) s) := by
  filter_upwards [h,hr.tangent] with s hs ht i hi hi'
  have hz (j : ℤ) : layer (r s) j 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [layer_apply,hr.zero]
    rfl
  have hpair : Orbit.pair (layer (r s)) i = adjacent (r s) i := by
    funext k
    apply ContinuousMultilinearMap.ext
    intro _
    rfl
  refine posterior (T := (u s i).forward D') (Z₀ s i).law_one
    (Z₀ s (i+1)).law_one i hz (ht _ hi') ?_
  intro k v
  rw [hpair]
  exact hs _ hi hi' k v

def localWords (q : E →L[ℝ] ℝ) (f : Row B X) : ℤ → Reference.Expansion ℕ A X :=
  fun _ S a _ => (B.cylinders.entry S a).compFormalMultilinearSeries (f.law q)

theorem edge_words (h : Label.Exact l n (Row.base Z₀ u D') r)
    (hr : Compare.Response l n (Row.base Z₀ u D') B.mass (B.cylinders.operator D) r) :
    ∀ᶠ s in l, ∀ j : ℕ, j ≤ n s → 1 ≤ n s →
      Same (direction r (fun _ => -(j:ℤ)) s)
        (B.cylinders.words (Row.base Z₀ u D') r)
        (localWords (Z₀ s (-(j:ℤ))).law (u s (-(j:ℤ)))) s j := by
  filter_upwards [edge h hr] with s hs j hj hn S a
  have he := hs (-(j:ℤ)) (by omega) (by omega)
  rw [Cylinders.words,localWords,← Orbit.observe_comp,Row.law,Kernel.sum_comp,Kernel.const_comp,← he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
