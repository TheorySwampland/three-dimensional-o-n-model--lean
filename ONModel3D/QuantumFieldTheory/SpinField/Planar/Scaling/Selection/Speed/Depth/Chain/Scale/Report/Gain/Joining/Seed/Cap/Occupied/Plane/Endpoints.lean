module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Coarse
import Mathlib.Tactic.Linarith

/-! Register every station of the finer chart at both endpoints of the very same pressure path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Precision.Visit (fine_mesh)
open Lookup.Symmetry.Interval.Leg (power_top)
open scoped Topology Classical

variable {κ : Type} {F G : Frame κ} {b : ℝ} {M : Projection.Registration.Model F}
    {H k m β N : ℕ} {χ : Atlas.Resolution}

local notation "mesh₀" => Recovery.Letter.Bump.mesh

theorem fine_lattice (hβ : _root_.Odd β) (hp : F.period = β)
    (hb : (χ.b:ℝ) = F.ratio.val^(m+1)) (he : G.period = F.period)
    (hH : ∃ p : ℤ, (mesh₀ H).val = F.period^p) (k : ℕ) :
    ∃ p : ℤ, (mesh₀ (fineAt χ H β k)).val = G.period^p := by
  have hj : (χ.b:ℝ) = F.period^(F.long*(m+1)) := by
    rw [hb,pow_mul]
    rfl
  rw [he]
  exact refine_lattice (F := F) hβ (m := 1) (by rw [pow_one,hp])
    (refine_lattice (jump_odd hβ hp hb) hj hH k) 3

theorem present (hβ : _root_.Odd β) (h₂ : 2 ≤ β)
    (hN : χ.N = resolution H) (hb : _root_.Odd χ.b)
    (hr : M.radius = 24) (k : ℕ) :
    2*(1/((χ.width k):ℝ)) + (mesh₀ (fineAt χ H β k)).val ≤ M.radius*(1/((χ.width k):ℝ)) := by
  rw [exact_grid hN hb]
  exact coarse hβ h₂ hr

theorem terminal (hβ : _root_.Odd β) (h₂ : 2 ≤ β)
    (hN : χ.N = resolution H) (hb : _root_.Odd χ.b)
    (hr : M.radius = 24) (k : ℕ) :
    2*(1/((χ.width (k-k)):ℝ)) + (mesh₀ (fineAt χ H β k)).val ≤
      M.radius*(1/((χ.width (k-k)):ℝ)) := by
  have hw : χ.width (k-k) ≤ χ.width k := by
    rw [Nat.sub_self,Atlas.Resolution.width,pow_zero,mul_one]
    exact Nat.le_mul_of_pos_right _ (pow_pos (zero_lt_one.trans χ.hb) _)
  have hu := one_div_le_one_div_of_le (Nat.cast_pos.mpr (χ.width_pos (k-k)) : (0:ℝ) < _)
    (Nat.cast_le.mpr hw)
  have hx := present hβ h₂ hN hb hr k
  rw [hr] at hx ⊢
  linarith only [hu,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
