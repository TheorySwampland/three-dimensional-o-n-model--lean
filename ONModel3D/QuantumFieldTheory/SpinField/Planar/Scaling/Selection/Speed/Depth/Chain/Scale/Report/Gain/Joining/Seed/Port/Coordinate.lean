module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Canvas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Stored
import Mathlib.Tactic.Abel

/-! Use a single lattice chart for raw spins and all the local
letters. Translate the center before testing membership in the short record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open Stress.Fixed.Construction.Mesh.Root
variable {n t : ℕ} {i : Site} {T : Finset Site}

open Shield.Layer (Pixel)
open Shield.Lattice
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
variable {r w : ℕ} {p : Pixel D} {x y : Site} {σ : Shield.Layer.Sensor D}

def origin (m : ℕ) (v i : Site) := Shield.Lattice.axis 1 (width m • v + i)

def slot (D : Layout m) (v : Site) (p : Pixel D) := D.slot (.inl p) - width m • v

theorem within (hp : allowed D L 0 w r (origin m v i) (.inl p)) :
    slot D v p ∈ Trace.window w i := by
  have hd := hp.2
  change dist (Shield.Lattice.axis 1 (width m • v + i)) (Shield.Lattice.axis (size m L 0 0) (D.slot (.inl p))) ≤
    scope w r (size m L 0 0) at hd
  rw [size_self,axis_dist one_pos,one_mul,dist_comm,dist_eq_norm] at hd
  apply mem_move_box.mpr
  rw [dist_eq_norm,slot,sub_sub]
  simpa only [scope,sub_self,mul_zero,add_zero] using hd

theorem translate_tile :
    x - translation m L v ∈ tile 0 L (y - width m • v) ↔ x ∈ tile 0 L y := by
  rw [tile,tile,Block.mem_move_box,Block.mem_move_box]
  simp only [translation,Block.center,zero_add,smul_sub]
  rw [sub_sub_sub_cancel_right]

theorem move_tile :
    translation m L v + x ∈ tile 0 L (width m • v + y) ↔ x ∈ tile 0 L y := by
  simpa only [add_sub_cancel_left] using
    (translate_tile (m := m) (L := L) (v := v) (x := translation m L v + x) (y := width m • v + y)).symm

theorem located (g : Scene D L 0 w r (origin m v i) σ)
    (hp : allowed D L 0 w r (origin m v i) (.inl p)) (hx : x ∈ σ p) :
    Block.index 0 L (x-translation m L v) = slot D v p :=
  Block.mem_tile.mp (translate_tile.mpr ((g.reads _ (g.covered hp)).le hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
