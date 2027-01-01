module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Pair.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Distances use the Euclidean norm in the continuum and cubes
in the lattice. A rational upper bound for the cube diagonal keeps
a strict margin on both sides of the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Letter.Packet.Field.Annulus (within beyond band)
open Division (Covers)

variable {i : Site} {n k : ℕ} {R : ℝ}

theorem mesh_pos (n : ℕ) : 0 < (width n:ℝ) := Nat.cast_pos.mpr (width_pos n)

theorem mesh_limit : Tendsto (fun n => (width n:ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (show Tendsto width atTop atTop from tendsto_atTop.2 fun m => ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  unfold width
  omega

theorem scaled (n : ℕ) (i : Site) :
    QFTInfra.Foundation.radius (Division.center n i) * width n = QFTInfra.Foundation.radius (embed i) := by
  rw [Division.center,Stress.Geometry.radius_smul (inv_nonneg.mpr (mesh_pos n).le),mul_comm,
    ← mul_assoc,mul_inv_cancel₀ (mesh_pos n).ne',one_mul]

theorem box_of_radius (h : QFTInfra.Foundation.radius (embed i) ≤ k) : i ∈ box k := by
  rw [box_mem_iff]
  intro j
  have hj : |(i j : ℝ)| ≤ QFTInfra.Foundation.radius (embed i) := by
    change |embed i j| ≤ _
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (fun t _ => sq_nonneg (embed i t)) (mem_univ j)
  exact_mod_cast abs_le.mp (hj.trans h)

theorem diagonal (h : i ∈ box k) :
    QFTInfra.Foundation.radius (embed i) ≤ 26/15*(k:ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, (k:ℝ)^2 := by
      refine sum_le_sum fun j _ => ?_
      have hj : |embed i j| ≤ (k:ℝ) := by
        change |(i j:ℝ)| ≤ _
        exact abs_le.mpr (by exact_mod_cast (box_mem_iff i k).mp h j)
      exact sq_le_sq.mpr (hj.trans (le_abs_self _))
    _ = 3*(k:ℝ)^2 := by simp
    _ ≤ _ := by nlinarith [sq_nonneg (k:ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
