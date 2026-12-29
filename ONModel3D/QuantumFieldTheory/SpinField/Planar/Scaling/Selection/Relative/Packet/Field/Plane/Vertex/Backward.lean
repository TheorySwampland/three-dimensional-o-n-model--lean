module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Strip
import Mathlib.Tactic.Positivity

/-! The calibrated direction gives a strictly positive area
contribution below the midplane. First fix the insertion height
and the normal cutoff, then let the transverse side length grow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation (radius)
open Stress.Insertion.Radial (Lowest Eigen)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Reference Meet.Reading
open LocalTest (regular)
open Low (Observation Setup)
open Meet.Restart.Layer (slice_summable slice_hasSum)
local notation "G" => magneticExtension (normalizedKernel Q)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v : Model Q Δ m A} (h : Joint Q) {z : space Q Δ}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Annulus.Symmetry.Physical.Translation (shift)
open Annulus (move move_preserving move_add)
open Recovery.Strong.Magnetic (info)

def probe (v : Model Q Δ m A) (z : space Q Δ) (F : regular v.fixed) (x : Point 2) :=
  ⟪insertion v.system h z x unit,lift v F.val⟫

theorem backward_limit (v : Model Q Δ m A) (z : space Q Δ) (F : regular v.fixed)
    {t : ℕ} (hs : ∀ j ≤ (0:ℤ), Summable (fun y => probe h v z F (spot t j y))) (L : ℕ) :
    Tendsto (fun M => ⟪lift v (row M (backward v F L)).val,row M (face v.system h z t)⟫)
      atTop (𝓝 (∑ j ∈ negative L, weight L j * ∑' y, probe h v z F (spot t j y))) := by
  let A := fun j y => lift v (atSite v F j y).val
  have he (M : ℕ) : lift v (row M (backward v F L)).val =
      ∑ j ∈ negative L, weight L j • row M (A j) := by
    simp only [row,backward,A,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul]
    rw [Finset.sum_comm,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_comm,Finset.smul_sum]; simp only [Finset.smul_sum]
  simp_rw [he,sum_inner,real_inner_smul_left]
  refine tendsto_finsetSum _ fun j hj => Tendsto.const_mul _ ?_
  exact area (hs j (negative_mem.mp hj).2) (point_pair h v z F t j)

theorem below_signal {r : ℕ} (b : Setup v r) (u : Fin r → ℝ) (hu : u ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 4*t ≤ L → ∀ᶠ M in atTop,
      K/(t:ℝ)^3 ≤ ⟪lift v (row M (backward v (b.potential u) L)).val,
        row M (face v.system h (b.state u) t)⟫ := by
  let F := probe h v (b.state u) (b.potential u)
  have hp : 0 < ‖b.state u‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (fun he => hu (b.state_zero u he)))
  obtain ⟨K,hK,hb⟩ := strip (f := F) hp (calibrated h b u)
  refine ⟨K/2,half_pos hK,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with t ht ht' L hL
  have hk := div_lt_div_of_pos_right (half_lt_self hK)
    (by positivity : 0 < (t:ℝ)^3)
  exact ((backward_limit h v _ _ ht.1 L).eventually
    (lt_mem_nhds (hk.trans_le (ht.2 L hL)))).mono fun _ hM => hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
