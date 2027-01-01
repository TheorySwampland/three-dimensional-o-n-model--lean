module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Mild
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local regularity charge and the unit counterterm enter linearly. The cost of the primitive at the outer projection is kept separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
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
variable {s : Schedule ν B} {J E : ℝ}


def tune (s : Schedule ν B) (K x : ℝ) : Schedule ν B :=
  {s with H := 1 + |K| *exp (K*x), holder := by positivity, D := exp (2*x)}

namespace Mild

theorem holder (s : Schedule ν B) (K : ℝ) : Mild (fun x => (tune s K x).H) :=
  (fixed 1).add ((fixed _).mul (rate _))

theorem short (s : Schedule ν B) (K : ℝ) :
    Mild (fun x => Equator.Quiet.Profile.Insertion.Short.fee s.P s.T s.C s.K (tune s K x).H s.σ) := by
  unfold Equator.Quiet.Profile.Insertion.Short.fee Equator.Quiet.Profile.Insertion.Short.coefficient Equator.Quiet.Profile.Insertion.Short.band
  exact (((fixed _).add ((fixed _).mul ((fixed _).add ((fixed _).mul
    (((holder s K).mul (fixed _)).add (fixed _)))))).add (fixed _)).mul (fixed _)

theorem count (s : Schedule ν B) (K η μ : ℝ) :
    Mild (fun x => Frame.countUnit s.T s.C (tune s K x).D η μ) :=
  (fixed _).add (rate _)

theorem full (s : Schedule ν B) (K : ℝ) :
    Mild (fun x => (tune s K x).full) := by
  change Mild (fun x => Source.Expansion.wallCharge s.P s.T s.C s.K (tune s K x).H s.σ
    (Source.Expansion.counter s.T s.C (tune s K x).D))
  unfold Source.Expansion.wallCharge Source.Expansion.counter
  exact ((fixed _).mul (((fixed _).add (short s K)).mag)).add
    ((fixed _).mul ((fixed _).add (rate 2).mag))

theorem restore (s : Schedule ν B) (K : ℝ) :
    Mild (fun x => Wall.restoring (tune s K x)) := by
  change Mild (fun x => Frame.restoreUnit s.P s.T s.C s.K (tune s K x).H s.σ
    (tune s K x).D (1/4) (Wall.μ s.T) Wall.δ)
  unfold Frame.restoreUnit
  exact ((short s K).mul (fixed _)).add (((fixed _).mul (count s K _ _)).mul (fixed _))

theorem joined (s : Schedule ν B) (K : ℝ) :
    Mild (fun x => Cube.joined (tune s K x) (exp x)) := by
  unfold Cube.joined Wall.scalar Wall.passage
  dsimp only [tune]
  exact (fixed _).add ((fixed _).mul ((fixed _).mul basic))

theorem price (s : Schedule ν B) (C J K : ℝ) :
    Mild (fun x => fee (tune s K x) C J (exp x) (exp (4*x))) := by
  have h₁ : Mild (fun x => farCost (tune s K x) C) := by
    unfold farCost singleCost
    dsimp only [tune]
    exact ((fixed _).mul ((full s K).mul (fixed _))).mul (fixed _)
  have h₂ : Mild (fun x => restored (tune s K x) C J (exp x)) := by
    unfold restored Cube.cost Wall.scalar
    dsimp only [tune]
    exact ((((fixed _).mul (restore s K)).mul (fixed _)).add (fixed _)).add (joined s K)
  have h₃ : Mild (fun x => erased (tune s K x) C J (exp x)) := by
    unfold erased Cube.cost Wall.scalar Cube.emptyFee
    dsimp only [tune]
    exact (fixed _).add (joined s K)
  unfold fee
  dsimp only [tune]
  exact ((h₁.mag.add ((fixed _).mul h₂.mag)).add ((fixed _).mul h₃.mag)).add
    (((rate _).mul (fixed _)).mul (fixed _))

end Mild

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
