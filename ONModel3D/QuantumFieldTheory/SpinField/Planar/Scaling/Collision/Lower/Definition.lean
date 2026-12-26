module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Definition

/-! A short leg is a positive lattice window divided pointwise by
the two-point function. The radius is fixed during point splitting.
In a pair of short legs the outer radius is fixed while the inner
one decreases. All comparisons use the same filter on radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster spot atom one table)
open Collision.Ring (Wall Zone shell)
open Pole (tip)
open Replica.Free (Dose)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

/-- Dyadic radii make every fixed window center an exact lattice
point on sufficiently fine meshes, also after reflection at the tip. -/
def radial : Ultrafilter ℝ :=
  (Ultrafilter.of (atTop : Filter ℕ)).map NonGaussian.Harmonic.Spatial.unit

theorem radial_le : (radial : Filter ℝ) ≤ 𝓝[>] 0 := by
  rw [radial, Ultrafilter.coe_map]
  exact tendsto_nhdsWithin_iff.mpr
    ⟨NonGaussian.Harmonic.Spatial.unit_zero
      (tendsto_id.mono_left (Ultrafilter.of_le _)),
      Filter.Eventually.of_forall NonGaussian.Harmonic.Spatial.unit_pos⟩

theorem radial_dyadic :
    ∀ᶠ r in (radial : Filter ℝ), ∃ m : ℕ, r = NonGaussian.Harmonic.Spatial.unit m := by
  rw [radial, Ultrafilter.coe_map, eventually_map]
  exact Eventually.of_forall fun m => ⟨m,rfl⟩

def phase : Filter (ℝ × Stage) := (radial : Filter ℝ).curry cluster

def double : Filter (ℝ × ℝ × Stage) := (radial : Filter ℝ).curry phase

def zone (Δ r : ℝ) := shell Δ 0 tip r

def window (D : Zone) (n : ℕ) : Dose :=
  ∑ i ∈ D.sites n, (D.shape (point n i) / (D.sites n).card) • atom i

def short (Δ r : ℝ) (a : Stage) := window (zone Δ r) a.2

def mean (B : Finset ℝ) (f : ℝ → ℝ) := (∑ r ∈ B, f r) / B.card

def mix (Δ : ℝ) (B : Finset ℝ) (a : Stage) : Dose :=
  (B.card : ℝ)⁻¹ • ∑ r ∈ B, short Δ r a

def wall (c : ℝ) : Wall := ⟨0,c,true⟩

def image (c : ℝ) := (wall c).mirror 0

def ref (ν : State) (z : UnitFn) (a : Stage) (v : Dose) :=
  (table ν z a.2 [spot 0 a,spot 0 a] [v,spot tip a]).re

def slope (ν : State) (z : UnitFn) (Δ : ℝ) :=
  limUnder phase fun p => ref ν z p.2 (short Δ p.1 p.2)

def single (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (v : Dose) :=
  one ν z a.2 0 ((wall c).height a.2) [spot 0 a] [] [spot 0 a,spot 0 a] [v]

def cross (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (u v : Dose) :=
  one ν z a.2 0 ((wall c).height a.2) [spot 0 a,spot 0 a] [u] [spot 0 a,spot 0 a] [v]

def contact (ν : State) (z : UnitFn) (a : Stage) (u v : Dose) :=
  (table ν z a.2 [spot 0 a,spot 0 a] [v,u]).re

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
end
