module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean

/-! Subtract the local change inside the hole before pricing the point response. Both mean and kernel use translations of the same physical field. -/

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

def legMean (F : Frame) (u : ℝ) (f ω : Point 2 → ℝ) (x : Point 2) :=
  cov F f (F.insert u 0 f ω) (F.point x) - cut u x * F.mean f (bulk F u 0 f * F.point x)

def kernel (F : Frame) (u : ℝ) (W ω : Point 2 → ℝ) (x : Point 2) :=
  let f := F.source W ω
  drive F f ω x * legMean F u f ω x

def length (t σ : ℝ) (c y : Point 2) :=
  t + log (Source.Motion.D σ (exp (-t) • (y+c)))

def window (w : Window) (c y : Point 2) := cut w.f (y+c)

def field (F : Frame) (w : Window) (t σ : ℝ) (c : Point 2) :=
  F.source (window w c) (length t σ c)

def one (F : Frame) (w : Window) (t σ : ℝ) (c : Point 2) :=
  F.one w.u 0 (field F w t σ c) (length t σ c)

def point (F : Frame) (w : Window) (t σ : ℝ) (c x : Point 2) :=
  legMean F w.u (field F w t σ c) (length t σ c) x

def shape (u : ℝ) (x : Point 2) := (‖x‖+u)^(-(3:ℝ)) + ‖x‖^(-(2:ℝ))

structure Bound (F : Frame) (w : Window) (t σ E C : ℝ) : Prop where
  left : ∀ c, ‖c‖ ≤ E → |one F w t σ c| ≤ C
  left_change : ∀ c, ‖c‖ ≤ E → ∀ d, ‖d‖ ≤ E →
    |one F w t σ c - one F w t σ d| ≤ C*‖c-d‖^(1/2:ℝ)
  sensor : ∀ c, ‖c‖ ≤ E → ∀ x, x ≠ 0 → ‖x‖ ≤ 2*E →
    |point F w t σ c x| ≤ C*shape w.u x
  sensor_change : ∀ c, ‖c‖ ≤ E → ∀ d, ‖d‖ ≤ E → ∀ x, x ≠ 0 → ‖x‖ ≤ 2*E →
    |point F w t σ c x - point F w t σ d x| ≤ C*shape w.u x*‖c-d‖^(1/2:ℝ)
  far : ∀ x, 1 ≤ ‖x‖ → |point F w t σ 0 x| ≤ C

structure Time (F : Frame) (w : Window) (t t' σ E C : ℝ) : Prop where
  left : ∀ c, ‖c‖ ≤ E → |one F w t σ c - one F w t' σ c| ≤ C*|t-t'|^(1/2:ℝ)
  sensor : ∀ c, ‖c‖ ≤ E → ∀ x, x ≠ 0 → ‖x‖ ≤ 2*E →
    |point F w t σ c x - point F w t' σ c x| ≤ C*shape w.u x*|t-t'|^(1/2:ℝ)

def Estimate (s : Scene hν hS hp) (r : Rates) (K γ N η : ℝ) :=
  ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ t ∈ Icc (0:ℝ) (1+3*γ*M), ∀ σ ∈ Icc (exp (-(γ*M))) (exp (γ*M)),
      Bound F w t σ (exp (γ*M)) (K*s.size z*exp (K*γ*M)) ∧
      ∀ t' ∈ Icc (0:ℝ) (1+3*γ*M),
        Time F w t t' σ (exp (γ*M)) (K*s.size z*exp (K*γ*M))

def General (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∀ r : Rates, s.Room r δ C₀ →
    ∀ γ ∈ Ioc (0:ℝ) (δ*r.b_f), ∃ N : ℝ, ∃ η > (0:ℝ), Estimate s r K γ N η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
