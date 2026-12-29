module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Price

/-! # The dyadic parent and the child retained from the preceding pass -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window Equator.Window.Ramp Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry
open NonGaussian.Encounter (cube)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i j : ℕ}

def length (i : ℕ) := trialRadius t.r N t.α (step t.J) (t.height i)

def outerRadius (i : ℕ) := wallRadius t.r N t.α (step t.J) (t.height i)

def mesh (i : ℕ) := period t.r N (t.height i + step t.J)

def parent (o : Site) (i : ℕ) :=
  cube (corner (t.mesh i) (cell (t.mesh i) o)) (t.mesh i)

def child (o : Site) : ℕ → Finset Site
  | 0 => move o (box t.r)
  | i+1 => t.parent o i

theorem height_zero : t.height 0 = 0 := by simp [height]

theorem height_succ (i : ℕ) : t.height (i+1) = t.height i + step t.J := by
  simp only [height,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem height_nonneg (i : ℕ) : 0 ≤ t.height i :=
  mul_nonneg (Nat.cast_nonneg i) t.resolution.width.le

theorem height_mono : Monotone t.height :=
  fun _ _ hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) t.resolution.width.le

theorem mesh_pos (i : ℕ) : 0 < t.mesh i := period_pos t.size.positive _ _

theorem mesh_dvd (hij : i ≤ j) : t.mesh i ∣ t.mesh j :=
  period_dvd t.r t.size.one (add_le_add_left (t.height_mono hij) _)

theorem parent_mem (o x : Site) (i : ℕ) :
    x ∈ t.parent o i ↔ cell (t.mesh i) x = cell (t.mesh i) o :=
  (cell_iff (t.mesh_pos i)).symm

theorem center_mem (o : Site) (i : ℕ) : o ∈ t.parent o i := (t.parent_mem ..).mpr rfl

theorem parent_mono (o : Site) (hij : i ≤ j) : t.parent o i ⊆ t.parent o j := by
  obtain ⟨k,hk⟩ := t.mesh_dvd hij
  intro x hx
  rw [parent_mem,hk,← cell_comp,← cell_comp]
  exact congrArg (cell k) ((t.parent_mem ..).mp hx)

theorem parent_eq {o p : Site} (i : ℕ) (hp : p ∈ t.parent o i) :
    t.parent p i = t.parent o i := by
  rw [parent,parent,(t.parent_mem ..).mp hp]

theorem parent_disjoint {o p : Site} (i : ℕ)
    (hne : t.parent o i ≠ t.parent p i) : Disjoint (t.parent o i) (t.parent p i) := by
  refine disjoint_left.mpr fun y hy hy' => hne ?_
  exact (t.parent_eq i hy).symm.trans (t.parent_eq i hy')

theorem parent_nested (o p : Site) (hij : i ≤ j) :
    t.parent o i ⊆ t.parent p j ∨ Disjoint (t.parent o i) (t.parent p j) := by
  by_cases he : t.parent o j = t.parent p j
  · exact .inl (he ▸ t.parent_mono o hij)
  exact .inr ((t.parent_disjoint _ he).mono_left (t.parent_mono o hij))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
