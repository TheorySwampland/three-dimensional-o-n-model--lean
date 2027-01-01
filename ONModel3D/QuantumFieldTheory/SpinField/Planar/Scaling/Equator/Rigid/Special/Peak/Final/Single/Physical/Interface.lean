module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Physical.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same physical panel supplies the mean, the optical derivative and the continuity estimates. Its regularity and prediction costs precede the choice of rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}

open Peak (Sample)
open Peak.Curvature
variable {o : Scene hν hS hp} {w : Window}


def Active (o : Scene hν hS hp) (r : Rates) (γ K R A : ℝ)
    (Z : Model ν (B+1) o.initial.g.cost) (z : Sample) :=
  let M := o.depth z.L z.R z.j
  let x := γ*M
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  0 ≤ M ∧ ∃ N, Panel F w (tune Z.base K x) Z.n Z.m Z.k (o.size z) z.ν
    (o.initial.g.c*M) Z.C Z.J (exp x) Z.K (exp (4*x)) N (exp (3*x)) (exp (R*x))
    (M/2) (K*exp (K*x)) (A*exp (A*x))

def Panels (o : Scene hν hS hp) (B K : ℝ) :=
  ∃ Z : Model ν (B+1) o.initial.g.cost, ∃ R ≥ (1:ℝ), ∃ A ≥ (1:ℝ),
    ∀ r : Rates, o.Room r (1/8) 1 → ∀ γ > (0:ℝ), o.Deep (Active o r γ K R A Z)

def Counted (F : Frame) (M a γ : ℝ) :=
  ∀ y : ℝ, |y| ≤ M/2 →
    |F.coefficient 1 y| ≤ exp (2*(γ*M))*a ∧
    |Source.Insertion.drift F.ν (F.t+y)| ≤ exp (γ*M)*a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
