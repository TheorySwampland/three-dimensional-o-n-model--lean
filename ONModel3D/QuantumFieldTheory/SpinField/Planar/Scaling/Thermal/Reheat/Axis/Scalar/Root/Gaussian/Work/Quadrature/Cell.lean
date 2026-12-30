module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Density.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Choice.Pitch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Projection.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Smear

/-! Evaluate thermal work by an exact integral in the exterior configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}
open Collision (cell rounded)
open Selection.Network.Eliminate.Origin.Cap.Traction (Steady Room)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential pairing velocity)

variable (u : Diagonal q d l r D) {f : Fin m → RealTest} {v : Config 2 m} {P : Potential}

/-- Matrix element of one moved strain at the actual cells of the exterior points. -/
def matrix (P : Potential) (k : ℕ) (a : Site) (y : Config 2 m) :=
  entry (q.b (u.i k)) (q.z (u.i k))
    (move a (q.localTensor d (u.j k) (u.i k) P a)) l (Collision.cell (u.spacing k) ∘ y)

def integrand (hf : ∀ i, HasCompactSupport ⇑(f i)) (P : Potential)
    (k : ℕ) (a : Site) (y : Config 2 m) :=
  u.matrix P k a y * u.tests hf k y

theorem at_cell (hS : IsRawField S) (hf : ∀ i, HasCompactSupport ⇑(f i)) (P : Potential)
    {k : ℕ} (hk : (u.spacing k).val ≤ 1) (a : Site) :
    Integrable (u.integrand hf P k a) ∧
    pairing (XY.freeState (q.b (u.i k))) (q.localTensor d (u.j k) (u.i k) P a) a
      (Selection.Network.Eliminate.Origin.Cap.Traction.word S (fun _ => q.z (u.i k)) (u.pitch k) (u.spacing k) hf l) =
      ∫ y : Config 2 m, u.integrand hf P k a y :=
  Forecast.quadrature_tensor hS (q.b (u.i k)) hk (q.z (u.i k))
    (continuous_move (q.continuous_localTensor d (u.j k) (u.i k) P a) a) l
    (windows (u.spacing k) (u.pitch k) hf)

def sites (k : ℕ) (a : Site) (y : Config 2 m) : Fin m → Site :=
  fun t => Collision.cell (u.spacing k) (y t) - a

theorem sites_eq (k : ℕ) (a : Site) (y : Config 2 m) :
    position (u.spacing k) ∘ u.sites k a y =
      relative (rounded (u.spacing k) ∘ y) (position (u.spacing k) a) := by
  funext i
  exact position_sub _ _ _

theorem matrix_eq (P : Potential) (k : ℕ) (a : Site) (y : Config 2 m) :
    u.matrix P k a y = ∑ p, ∑ t, gradient P (position (u.spacing k) a) p t *
      entry (q.b (u.i k)) (q.z (u.i k)) (q.table d (u.j k) (u.i k) p t) l (u.sites k a y) := by
  rw [matrix,entry_move,q.entry_localTensor]
  rfl

theorem vanishes {k : ℕ} {a : Site} (hx : ¬Active P (position (u.spacing k) a))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    u.integrand hf P k a = 0 := by
  funext y
  rw [integrand,matrix_eq,Finset.sum_eq_zero,zero_mul]
  · rfl
  intro p _
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [show gradient P (position (u.spacing k) a) p t = 0 from
    Classical.byContradiction fun he => hx ⟨p,t,he⟩,zero_mul]

theorem limit_zero {x : Point 2} (hx : ¬Active P x) (f : Fin m → RealTest) (l : Fin m → Fin 2)
    (d : Design) (S : LatticeFamily) (Q : FieldLaw 2) :
    Motion.mixed (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) f x = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  change Motion.density (d.limitTensor S Q) l (Selection.Network.Eliminate.Origin.Cap.Traction.current P) y x * _ = 0
  rw [limit_density,Finset.sum_eq_zero,zero_mul]
  intro p _
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [show gradient P x p t = 0 from Classical.byContradiction fun he => hx ⟨p,t,he⟩,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal
end
