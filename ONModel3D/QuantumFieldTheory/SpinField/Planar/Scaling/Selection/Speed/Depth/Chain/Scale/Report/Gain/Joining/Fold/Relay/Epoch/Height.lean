module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Obtain the actual height and the fixed transfer threshold at every stop for the same cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical NonGaussian Filter MeasureTheory Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open scoped Topology

variable {m L s j n i B : ℕ} {R r : Spacing}
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {U : Set (FieldLaw 2)}

variable {H : ℝ → ℝ} {β : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : 1 < width m) (hβ : 0 < β) (hH : Envelope H (log (width m)))
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q (log (width L)) (log (width m))) w)
    (hc : Depth.Common (Depth.visit ν S p Q (log (width L)) (log (width m))) w J)
    (hU : U ∈ 𝓝 Q)

include hν hS hp hm hβ hH hv hw hc hU

open Network.Eliminate (low sampleMesh)
open Network.Flow.Mark (Book)

variable {κ : Type} [Fintype κ] {b : Book κ} {d A₀ C b₀ : ℝ}
    [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)}

local notation "X₀" => Short.inner hν R b.unit b.base b.left
local notation "Y₀" => Short.outer hν R b.unit b.base b.right

theorem height (hB : 1 ≤ B)
    (he : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
      Height.Effective e ν A₀ C b₀ B i (X₀ i) (Y₀ i)) (s n₀ : ℕ) :
    ∀ᶠ n in Depth.visit ν S p Q (log (width L)) (log (width m)),
      ∀ j ≤ actual w J n, ∀ r : Spacing, 1 ≤ r.val → ∀ i : ℕ,
      (B:ℝ)^i*r.val ≤ (width m:ℝ)^j →
      let t := Layout.wall (depth m L s n j) B R r i
      n₀ ≤ t ∧ Height.Effective e ν A₀ C b₀ B t (X₀ t) (Y₀ t) := by
  let P := fun i => n₀ ≤ i ∧ Height.Effective e ν A₀ C b₀ B i (X₀ i) (Y₀ i)
  have hP : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U → P i := by
    filter_upwards [he,eventually_ge_atTop n₀] with i hi hn hw using ⟨hn,hi hw⟩
  exact all_walls hw hc inf_le_left hm hB L s
    (visit hν hS hp hm hβ hH hv hw hc hU s) hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
