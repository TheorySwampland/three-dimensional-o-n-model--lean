module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Regular

/-! First variations of the two Ward residuals along a change of optical length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

structure Data (F : Frame) (B D E M : ℝ) (W ω g : Point 2 → ℝ) : Prop where
  regular : Ward.Regular B D M (F.source W ω) ω
  length : ∀ x, ‖x‖ ≤ E+2 → |ω x| ≤ M/3
  smooth : ContDiff ℝ 1 W
  compact : HasCompactSupport W
  direction : ContDiff ℝ 1 g
  bound : ∀ x, |g x| ≤ D
  slope : ∀ x y, |g x - g y| ≤ D * dist x y

def plain (F : Frame) (w : Window) (W ω g : Point 2 → ℝ) (o : Point 2) (a : ℝ) :=
  let u := ω + a • g
  let f := F.source W u
  Ward.scalar F (Ward.dilation o) f u - Ward.total F w.u w.L f u

def marked (F : Frame) (w : Window) (W ω g : Point 2 → ℝ) (i : Fin 3) (a : ℝ) :=
  let u := ω + a • g
  let f := F.source W u
  Ward.marked F w.u i f u - 2 * F.moment w.u w.v w.a w.L f u i

structure Estimate (F : Frame) (w : Window) (B D E M e : ℝ) : Prop where
  plain : ∀ W ω g, Data F B D E M W ω g → ∀ o : Point 2, ‖o‖ ≤ D →
    ∃ v : ℝ, HasDerivAt (Variation.plain F w W ω g o) v 0 ∧ |v| ≤ e
  center : ∀ W ω g, Data F B D E M W ω g → ∀ i : Fin 3,
    ∃ v : ℝ, HasDerivAt (marked F w W ω g i) v 0 ∧ |v| ≤ e

def General (s : Scene hν hS hp) :=
  ∀ B > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∃ δ₀ ∈ Ioc (0:ℝ) (δ/10^12),
    ∃ C₀ ≥ (1:ℝ), ∀ r : Rates, s.Room r δ₀ C₀ →
    ∃ K ≥ (1:ℝ), ∃ ε ≥ δ*r.b₂/10^6, ∃ N : ℝ, ∃ η > (0:ℝ),
    ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      let M := s.depth z.L z.R z.j
      let D := exp (ε*M)
      let E := exp (8*δ*r.b₂*M)
      Estimate (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j) B D E M (K/D)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
