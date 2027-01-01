module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Window

/-! Positive increments are scaled before insertion. This keeps both the uniform norm and the integrated mass on the fixed unit scale, including the outer cutoff. -/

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

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Insertion (driveTest)

structure Increment (v : Point 2 → ℝ) : Prop where
  source : PositiveSource v 1
  mass : (∫ y, v y) ≤ 1
  regular : ∀ y, ‖y‖ ≤ 1 → |v y - v 0| ≤ ‖y‖^(1/2:ℝ)

def Step (f g : Point 2 → ℝ) (A : ℝ) :=
  ∃ t ∈ Icc (0:ℝ) A, ∃ u v : Point 2 → ℝ, Increment u ∧ Increment v ∧
    f + t • u = g + t • v

def Test (B : ℝ) (g : Point 2 → ℝ) :=
  Continuous g ∧ (∀ x, |g x| ≤ B) ∧ ∀ x y, |g x - g y| ≤ B*‖x-y‖

def slope (F : Frame) (w : Window) (t σ : ℝ) (c : Point 2) (g : Point 2 → ℝ) :=
  driveTest F (field F w t σ c) (length t σ c) g

def LocalSource (F : Frame) (w : Window) (t σ : ℝ) (c : Point 2) (B L H : ℝ) :=
  PositiveSource (field F w t σ c) B ∧
  (∀ y, ‖y‖ ≤ 1 → |field F w t σ c y - field F w t σ c 0| ≤ H*‖y‖^(1/2:ℝ)) ∧
  |length t σ c 0| ≤ L ∧
  ∀ J ≥ (1:ℝ), ∀ g, Test J g → ∃ u v, Increment u ∧ Increment v ∧
    slope F w t σ c g = (H*J) • (u-v)

structure Data (F : Frame) (w : Window) (σ T E B L H : ℝ) : Prop where
  local_bound : ∀ t ∈ Icc (0:ℝ) T, ∀ c, ‖c‖ ≤ E → LocalSource F w t σ c B L H
  change : ∀ t ∈ Icc (0:ℝ) T, ∀ c, ‖c‖ ≤ E →
    ∀ t' ∈ Icc (0:ℝ) T, ∀ d, ‖d‖ ≤ E →
    let R := (|t-t'|+‖c-d‖)^(1/2:ℝ)
    Step (field F w t σ c) (field F w t' σ d) (H*R) ∧
    |length t σ c 0 - length t' σ d 0| ≤ H*R

def Geometric (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
  ∀ r : Rates, s.Room r δ C₀ → ∀ γ ∈ Ioc (0:ℝ) (δ*r.b_f),
    ∃ N : ℝ, ∃ η > (0:ℝ), ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      let M := s.depth z.L z.R z.j
      let F := s.frame r z.L z.R z.j
      let w := s.window r z.L z.R z.j
      ∀ σ ∈ Icc (exp (-(γ*M))) (exp (γ*M)),
        Data F w σ (1+3*γ*M) (exp (γ*M)) B (M/2) (K*exp (K*γ*M))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
