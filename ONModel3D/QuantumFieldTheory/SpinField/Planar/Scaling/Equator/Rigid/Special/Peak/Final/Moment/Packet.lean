module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Chain

/-! Frame data used by the two-direction and the screened-moment estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

structure Packet (F : Frame) {A : ℝ} {g : Primitive.Control} (S : Shell F.ν A g)
    (w : Window) (M a q p C l : ℝ) : Prop where
  small : q ∈ Icc 0 p
  exponent : 0 < p
  budget : 1 ≤ C
  time : M ≤ F.t
  depth : 0 ≤ M
  range : exp (-(g.c*M/16)) ≤ l
  aperture : l ≤ w.v
  outer : w.u ≤ S.μ*w.a
  inner : w.v ≤ w.u
  width : w.a ≤ 1
  test : 1 ≤ w.f
  edge : w.f ≤ w.L
  large : 4*w.L ≤ exp (g.c*M/4)
  smooth : F.ρ = l^2
  primitive : Primitive F.ν F.V (exp F.t) M g.c g.cost q a F.A
  slice : Source.Cloud.Slice F g.cost a q (g.c*M) l
  common : ∃ L₀, F.PairWindow S M a q l C p L₀ ∧
    ∃ (Y : ℝ → FieldLaw 2) (O : Set (FieldLaw 2)) (T : ℝ),
      Primitive.Access g F.ν Y O T ∧ T ≤ L₀ ∧
        ∀ t ∈ Icc L₀ (F.t + g.c*M), Y t ∈ O

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
