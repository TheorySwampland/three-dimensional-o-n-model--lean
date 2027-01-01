module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Distance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Leave a one-step radial margin for localization. In lattice
units the cube half-widths are eight and nine times one integer. -/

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
open Division (center Covers)

variable {i : Site} {n k : ℕ} {R : ℝ}

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

def unit (R : ℝ) (n : ℕ) := ⌊(4*R/63) * width n⌋₊
def edge (R : ℝ) (n : ℕ) := 9 * unit R n

def annulus (R : ℝ) (n : ℕ) : Finset Site :=
  (box ⌈R*width n⌉₊).filter fun i =>
    R/2*width n + 1 < ρ (embed i) ∧ ρ (embed i) + 1 < R*width n

theorem edge_limit (hR : 0 < R) : Tendsto (edge R) atTop atTop := by
  have ht : Tendsto (unit R) atTop atTop :=
    tendsto_nat_floor_atTop.comp (mesh_limit.const_mul_atTop (by positivity : 0 < 4*R/63))
  exact tendsto_atTop_mono (f := unit R) (fun n => by unfold edge; omega) ht

theorem annulus_mem :
    i ∈ annulus R n ↔ R/2*width n + 1 < ρ (embed i) ∧ ρ (embed i) + 1 < R*width n := by
  rw [annulus,mem_filter]
  exact and_iff_right_of_imp fun h =>
    box_of_radius ((lt_trans (lt_add_one _) h.2).le.trans (Nat.le_ceil _))

theorem room (hR : 0 < R) :
    ∀ᶠ n in atTop, R/2*width n + 1 ≤ ((8*unit R n:ℕ):ℝ) ∧
      26/15*(edge R n:ℝ) + 1 < R*width n := by
  filter_upwards [(mesh_limit.const_mul_atTop hR).eventually_ge_atTop 2048] with n hn
  have hw := mesh_pos n
  have h₁ : (unit R n:ℝ) ≤ (4*R/63) * width n := Nat.floor_le (by positivity)
  have h₂ : (4*R/63) * width n < (unit R n:ℝ) + 1 := Nat.lt_floor_add_one _
  simp only [edge,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [hn,h₁,h₂]

theorem contains (hR : 0 < R) :
    ∀ᶠ n in atTop, box (edge R n) \ box (8*unit R n) ⊆ annulus R n := by
  filter_upwards [room hR] with n hn i hi
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  exact annulus_mem.mpr ⟨hn.1.trans_lt (lt_of_not_ge (mt box_of_radius h')),
    (add_le_add (diagonal h) le_rfl).trans_lt hn.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
