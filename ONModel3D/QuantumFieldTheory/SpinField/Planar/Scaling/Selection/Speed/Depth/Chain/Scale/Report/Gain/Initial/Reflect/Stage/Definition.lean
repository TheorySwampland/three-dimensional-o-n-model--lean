module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Fault
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Mirror.Step

/-! Data used by all stages of the same-sign clump comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

/-- Two reported laws and their prices at one time of the chain. -/
structure Layer (A : Type) [MeasurableSpace A] where
  p : Letters A
  q : Letters A
  first : Price A
  second : Price A

/-- The geometry and threshold exponent of one clump stage. -/
structure Level (K : ℕ) where
  bands : Bands K
  wall : Fin (K^2+1) → ℕ
  exponent : ℝ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

structure Input (v : Parameters) (β : Group3 →* Equiv.Perm A) (x : Layer A) : Prop where
  first : Side v β x.p x.first
  second : Side v β x.q x.second
  hp : Homogeneous x.p
  hq : Homogeneous x.q
  pos : ∀ V y, 0 < entries x.p V y
  pos' : ∀ V y, 0 < entries x.q V y
  sym : Tier.Symmetric β x.p
  sym' : Tier.Symmetric β x.q

/-- The same rule acts on both sides from the fine layer y to x. -/
structure Passage (v : Parameters) (M : ℕ) (x y : Layer A) where
  rule : Site → Word A M → Law A
  lower : ∀ i z a, v.κ ≤ (rule i z).mass a
  first : Link v rule y.p x.p y.first x.first
  second : Link v rule y.q x.q y.second x.second

/-- One common symmetric statistic is used at all stages of a layer. -/
structure Frame (v : Parameters) (β : Group3 →* Equiv.Perm A) (x : Layer A)
    (m r R : ℕ) (θ : ℝ) where
  base : Input v β x
  T : Word A m → ℝ
  O : Set (Word A R)
  N : Set (Word A R)
  fixed : ∀ a y, T (carryWord β a m y) = T y
  rare : Rare x.p x.p x.q T θ v.d
  rare' : Rare x.q x.p x.q T θ v.d
  main : Screen x.p x.q T θ (sqrt v.d) (v.d^(1/40:ℝ)) r v.n O N
  ring : both x.p x.q (box R) O ≤ v.d^(1/5:ℝ)
  skip : both x.p x.q (box R) N ≤ v.d^v.a

/-- Numerical bounds fixed for an entire chain of mirror comparisons. -/
structure Plan (A : Type) [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Parameters) (K m t : ℕ) (θ ζ : ℝ) : Prop where
  uniform : Readout.Control A v.ν v.c v.C v.start v.d
  budget : Mirror.Budget K v.b v.d v.g v.a (2*v.C) ζ
  cap : Real.exp (-θ) ≤ v.d^v.a
  volume : ((box v.n).card:ℝ) ≤ v.C*v.d^(-(1/10:ℝ))
  small : v.d ≤ 1/2
  first : v.a+1 ≤ (K:ℝ)/20
  last : (K:ℝ)+1 ≤ v.J
  width : 2*(m+1) ≤ t
  clear : (m:ℝ)+1 ≤ v.d^v.c*t

structure Fits (v : Parameters) (m r R t : ℕ) {K : ℕ} (X : Level K) : Prop where
  positive : 0 ≤ X.exponent
  small : X.exponent ≤ 2*v.g
  gap : 8*(t:ℝ) < X.bands.gap
  room : r + m + X.bands.span ≤ v.n
  outer : v.n + (X.bands.span + m) ≤ R
  margin : ∀ j, Margin v (X.bands.edge j + m) (X.wall j)
  tiny : ∀ j, ((box (X.bands.core j)).card:ℝ)*v.d^(3/8:ℝ) ≤ v.d^(1/3:ℝ)

/-- Successive stages share the core and have strictly larger walls. -/
structure Advance (v : Parameters) (M m r t : ℕ) (ζ : ℝ) {K : ℕ} (X Y : Level K) : Prop where
  strict : Y.exponent + ζ ≤ X.exponent
  order : Y.exponent ≤ X.exponent
  same : ∀ j, X.bands.core j = Y.bands.core j
  wide : ∀ j, X.bands.edge j ≤ Y.bands.edge j
  spare : ∀ j, 4*(X.wall j+t) ≤ Y.bands.edge j
  height : ∀ j, ∃ l : ℕ, Leap v M l r ∧ 64*(X.wall j+1) ≤ l ∧
    2*(Y.bands.edge j + m + 1) ≤ l ∧ l ≤ Y.wall j ∧ (l:ℝ) ≤ v.d^v.c*Y.wall j

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
