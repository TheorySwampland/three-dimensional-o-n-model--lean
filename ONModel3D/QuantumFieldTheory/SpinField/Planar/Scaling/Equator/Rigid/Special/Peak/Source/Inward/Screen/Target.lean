module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Guard.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The screening hypothesis is needed at only one order for a given
power of decay. The cost exponent is fixed before that choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)
open Moment.Trial (Envelope Tails schedule)
open Guard (Scope)

variable {F : Frame} {w : Window} {f g ω b : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v B C M q p l H U D E K R η : ℝ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {n : ℕ}

open Source.Expansion (Series)
open Moment.Interpolate (Controlled)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {O : Set (FieldLaw 2)} {m k N j : ℕ} {W b₀ Z α A : ℝ} {z : Site}

def Target (η α : ℝ) (n P m j : ℕ) (Z A : ℝ) :=
  ∀ {F : Frame} {B : ℝ} {G : Primitive.Control} {Y : Shell F.ν B G}
    {w : Window} {M a q p C l H U D E K : ℝ} {f g ω : Point 2 → ℝ}
    {c x : Point 2} {J : Site → ℝ}
    {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p₀ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b₀ : ℝ},
    Y.η = η → 65 ≤ (n:ℝ)*(Y.σ/2) →
    ∀ h : Scope F Y w M a q p C l H U D E K f g ω,
    Suitable F 1 c J → Test 1 x g → 0 ≤ g →
    Shelter.Target ν S p₀ O b₀ Z j N → F.ν = ν →
    (N:ℝ) ≤ l*exp F.t → W ∈ Icc 20 (depth x) →
    Shelter.Visit ν S p₀ O F W →
    ((∀ y : Point 2, ‖y‖ ≤ W/4 → b₀ ≤ f y) ∨ (∀ y, dist y x ≤ W/4 → b₀ ≤ f y)) →
    ∀ i : Fin 3,
      (IsBoundedObservable F.A → CompactSource g →
        (∀ X ≥ U, Envelope F (schedule Y (zero_le_one.trans h.amp) h.pos (C*X^12) (F.mass f)) f g K) →
        Tails F w a f ω g J i U E α →
        |Moment.derivative F w a f ω J i g| ≤ A*U^P/W^m) ∧
      (depth x ≤ U → B ≤ U → ∀ b : Point 2 → ℝ, Test 1 x b →
        (∀ y : Point 2, dist y x ≤ 1 → |Source.Insertion.drift F.ν (F.t+ω y)/a| ≤ U) →
        |Moment.endpoint F w a f ω b J i| ≤ A*U^P/W^m)

structure WindowData (F : Frame) (Y : Shell F.ν B G) (w : Window)
    (M a q p C l H U D E K : ℝ) (f g ω : Point 2 → ℝ)
    (W Z : ℝ) (j : ℕ) (x c : Point 2) (J : Site → ℝ) : Prop where
  scope : Scope F Y w M a q p C l H U D E K f g ω
  weight : Suitable F 1 c J
  large : 20 ≤ W
  size : W ≤ depth x
  test : Test 1 x g
  screen : ∀ {z : Site} {R : ℝ}, U ≤ R → ∀ i, Trim.useAt F w i R⁻¹ R z →
    ∀ t ∈ Icc (0:ℝ) 1, Shelter.Bounds F z x f (affine f g t) ω w.u w.v a
      (Guard.price F R z) W Z j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Inward.Screen
end
