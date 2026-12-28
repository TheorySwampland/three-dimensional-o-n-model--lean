module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Definition

/-!
# Local magnetic flux laws for a single stress

The cutoff may have any smooth shape inside the ball. Only its
gradient enters the integral, so the stress is read on a compact
set separated from the magnetic points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading)

def unitShell : Set (Point 2) := {x | radius x ∈ Set.Icc 1 2}

theorem compact_unitShell : IsCompact unitShell := by
  refine (isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_Icc.preimage Geometry.continuous_radius) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Collision.norm_le_radius _).trans hx.2

abbrev Moving := (m : ℕ) → Tensor → (Fin m → Fin 2) → Point 2 → Config 2 m → ℝ

def pure (K : Kernel 2) (Δ B : ℝ) : Moving :=
  fun _ A l x y => Shear.single K Δ B A l (x,y)

def mixed (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) : Moving :=
  fun _ A l => Compact.active G c Δ B A l

def traction (g : RealTest) (a : Fin 3) (x : Point 2) : Tensor :=
  Matrix.of fun i j => (wardPartial ℝ i g x * WardFlux.specialField x a j +
    wardPartial ℝ j g x * WardFlux.specialField x a i) / 2

theorem traction_symm (g : RealTest) (a : Fin 3) (x : Point 2) :
    (traction g a x).IsSymm := by
  ext i j
  simp only [traction, Matrix.transpose_apply, Matrix.of_apply, add_comm]

def localFlux (T : Moving) {m : ℕ} (l : Fin m → Fin 2)
    (y : Config 2 m) (g : RealTest) (a : Fin 3) : ℝ :=
  ∫ x, T m (traction g a x) l x y

def legAction (Δ : ℝ) {m : ℕ} (F : Config 2 m → ℝ)
    (y : Config 2 m) (i : Fin m) (a : Fin 3) : ℝ :=
  fderiv ℝ F y (Pi.single i (WardFlux.specialField (y i) a)) + 2 * Δ * y i a * F y

def Inside (g : RealTest) (p : Point 2) (r : ℝ) : Prop :=
  tsupport ⇑g ⊆ {x | radius (x - p) < r}

def LegLaw (Δ : ℝ) (F : Reading) (T : Moving) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
    ∀ (i : Fin m) (a : Fin 3) (g : RealTest) (p : Point 2) (r : ℝ), 0 < r →
    Inside g p r → (∀ᶠ x in 𝓝 (y i), g x = 1) →
    (∀ j, j ≠ i → r < radius (y j - p)) →
    localFlux T l y g a = legAction Δ (F m l) y i a

def EmptyLaw (T : Moving) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective y →
    ∀ (a : Fin 3) (g : RealTest) (p : Point 2) (r : ℝ), 0 < r →
    Inside g p r → (∀ j, r < radius (y j - p)) →
    localFlux T l y g a = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
