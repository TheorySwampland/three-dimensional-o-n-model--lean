module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Visit

/-! Isolate the three lattice estimates used for the curvature dependence of the time delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def raw (F : Frame) (w : Window) (v σ : ℝ) (z : Point 2) :=
  Single.kernel F w.u (Single.window w 0) (Single.length v σ 0) z

def Uniform (s : Scene hν hS hp) (P : Frame → Window → ℝ → ℝ → ℝ → ℝ → Prop) :=
  s.Uniform fun r γ => ∃ C ≥ (1:ℝ), s.Late fun z =>
    let M := s.depth z.L z.R z.j
    P (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j)
      (s.size z) (r.b_x*M) (2*(γ*M)) C

def Central (s : Scene hν hS hp) :=
  Uniform s fun F w a m x C =>
    (∀ z : Point 2, ‖z‖ ∈ Icc (exp (-(9/10*m))) 1 →
      |raw F w 0 0 z| ≤ C*a*‖z‖^(-(4:ℝ))) ∧
    ∀ σ ∈ Icc (exp (-x)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/C →
    ∀ v ∈ Icc 0 (σ*L^2), ∀ z : Point 2, ‖z‖ ∈ Icc (exp (-(9/10*m))) L →
    |raw F w v σ z - raw F w 0 0 z| ≤ C*a*σ^(15/16:ℝ)*L^C*‖z‖^(-(4:ℝ))

def Shell (s : Scene hν hS hp) :=
  s.Uniform fun r γ => ∃ C ≥ (1:ℝ), ∀ n : ℕ, ∃ K ≥ (1:ℝ), s.Late fun z =>
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    let a := s.size z
    let m := r.b_x*M
    let x := 2*(γ*M)
    ∀ σ ∈ Icc (exp (-x)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/C →
    ∀ y : Point 2, ‖y‖ ∈ Icc L (exp m) →
    ∀ v ∈ Icc 0 (log (D σ y)), |Seam.k F w v σ y| ≤
      K*a*L^(-(n:ℝ))*σ^(-C)*(1+‖y‖)^(-(4:ℝ))

def Inner (s : Scene hν hS hp) :=
  Uniform s fun F w a m x C =>
    ∀ σ ∈ Icc (exp (-x)) (exp x), ∀ y : Point 2, ‖y‖ ∈ Icc (exp (-m)) 1 →
    ∀ v ∈ Icc 0 (log (D σ y)), |Seam.k F w v σ y| ≤
      C*a*(1+σ)^(1/4:ℝ)*‖y‖^(-(4:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
