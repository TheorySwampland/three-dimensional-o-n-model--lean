module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rounding
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A radius in any open positive interval avoids the countably many grid ties from every pattern, every scale and every later block width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open QFTInfra.Foundation (Point)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box point point_linear digit)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Menu (node rounded picked)
open Selection.Network.Flow.Slot (scale)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {m j : ℕ} {r s : ℝ} {x : Point 2}

def ClearAt (F : Frame κ) (r : ℝ) : Prop :=
  ∀ m j (i : Fin F.ends.count) a, Clear ((width m:ℝ) •
    (((scale F j).val/r) • (F.ends.inner i).point a))

private theorem half_ne (k : ℤ) : (k:ℝ) - 1/2 ≠ 0 := by
  rcases le_or_gt k 0 with h|h
  · have hh : (k:ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  have hh : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith

theorem clear_at (F : Frame κ) {l u : ℝ} (hl : 0 ≤ l) (h : l < u) :
    ∃ r ∈ Set.Ioo l u, ClearAt F r := by
  let I := (Σ i : Fin F.ends.count, Fin (F.ends.inner i).size)
  let bad : ℕ × ℕ × I × Fin 3 × ℤ → ℝ := fun a =>
    let i := a.2.2.1
    (width a.1:ℝ) * (scale F a.2.1).val * (F.ends.inner i.1).point i.2 a.2.2.2.1 /
      ((a.2.2.2.2:ℝ) - 1/2)
  obtain ⟨r,hr,hl',hu⟩ := ((Set.countable_range bad).dense_compl ℝ).exists_between h
  have hn : 0 < r := hl.trans_lt hl'
  refine ⟨r,⟨hl',hu⟩,fun m j i a z k he => hr ⟨(m,j,⟨i,a⟩,z,k),?_⟩⟩
  simp only [Pi.smul_apply,smul_eq_mul] at he
  change (width m:ℝ) * (scale F j).val * (F.ends.inner i).point a z / ((k:ℝ)-1/2) = r
  rw [div_eq_iff (half_ne k)]
  field_simp at he
  linarith only [he]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
