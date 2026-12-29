module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Limit
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Box readings with restart errors tending to zero determine a common
limiting table on all finite letter patterns. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open MeasureTheory Finset Filter Reference Meet.Reading
open Recovery.Letter (Word)
open scoped Classical Topology

theorem restart_table {l : Filter ℕ} [l.NeBot] {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {x y : ℕ → Letters A}
    {Y : (N : ℕ) → Word A N → ℕ → ℕ → ℝ}
    (hy : ∀ N v k, Tendsto (fun n => Y N v n k) l (𝓝 (entries (y k) (box N) v)))
    (hx : ∀ N, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ v k, ∀ᶠ n in l,
      |entries (x n) (box N) v - Y N v n k| ≤ δ k) :
    ∃ T : Table A, ∀ S w, Tendsto (fun n => entries (x n) S w) l (𝓝 (T S w)) ∧
      Tendsto (fun k => entries (y k) S w) atTop (𝓝 (T S w)) := by
  suffices ∀ (S : Finset Site) (w : ↥S → A), ∃ p : ℝ,
      Tendsto (fun n => entries (x n) S w) l (𝓝 p) ∧
        Tendsto (fun k => entries (y k) S w) atTop (𝓝 p) by
    choose T hT using this
    exact ⟨T, hT⟩
  intro S w
  obtain ⟨N, hN⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  obtain ⟨δ, hd, hδ⟩ := hx N
  choose p hp using fun v => restart_limit hd (hy N v) (hδ v)
  let W := univ.filter fun v => project (A := A) hN v = w
  exact ⟨∑ v ∈ W, p v,
    (tendsto_finsetSum W fun v _ => (hp v).1).congr fun n => fiber (x n).toMeasure hN w,
    (tendsto_finsetSum W fun v _ => (hp v).2).congr fun k => fiber (y k).toMeasure hN w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
