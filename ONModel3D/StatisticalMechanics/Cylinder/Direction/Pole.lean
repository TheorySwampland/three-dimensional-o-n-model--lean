module

public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Mean
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Group
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Definition

/-! The north pole and the projection of an orthogonal frame to its first column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction

open MeasureTheory Vacuum
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {t ε : ℝ}

def north (N : ℕ+) : Spin N := ⟨EuclideanSpace.single 0 1, by simp⟩

def column (g : GroupO N) : Spin N :=
  ⟨orthogonal g (north N).val, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere _⟩

theorem north_apply (N : ℕ+) (i : Fin N) : (north N).val i = if i = 0 then 1 else 0 := by
  simp [north]

theorem column_apply (g : GroupO N) (i : Fin N) : (column g).val i = g.val i 0 := by
  change g.val.mulVec (fun j => (north N).val j) i = _
  simp [Matrix.mulVec,dotProduct,north_apply]

theorem continuous_column : Continuous (column (N := N)) := by
  have hc : Continuous fun g : GroupO N => (fun i => (column g).val i) :=
    continuous_pi fun i => by simp only [column_apply]; exact Degree.continuous_coordinate i 0
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp hc).subtype_mk
    (fun g => (column g).property)

theorem stabilizer (g : GroupO N) : g ∈ Restriction.H N ↔ column g = north N := by
  rw [Restriction.mem_H]
  constructor
  · exact fun h => Subtype.ext <| PiLp.ext fun i => by rw [column_apply, h, north_apply]
  intro h i
  rw [← column_apply, h, north_apply]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction
end
