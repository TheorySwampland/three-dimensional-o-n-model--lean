module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean

/-! A remote scalar and a magnetic sensor inside the translated unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def Estimate (s : Scene hν hS hp) (r : Rates) (K ε γ N η : ℝ) :=
  ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ t ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc (exp (-(γ*M))) (exp (γ*M)),
    ∀ y : Point 2, exp (K*γ*M) ≤ ‖y‖ → ‖y‖ ≤ 16*w.L →
    ∀ x : Point 2, ‖x+y‖ ≤ 1 →
      let ω := fun a : Point 2 => t + log (Source.Motion.D σ (exp (-t) • (a+y)))
      let f := F.source (fun a => cut w.f (a+y)) ω
      |cov F f (F.insert w.u 0 f ω) (F.point x)| ≤
        s.size z * K * exp (K*γ*M) * (1+‖y‖)^(-3-ε)

def General (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∀ r : Rates, s.Room r δ C₀ →
    ∃ K ≥ (1:ℝ), ∃ ε > (0:ℝ), ∀ᶠ γ in 𝓝[>] (0:ℝ),
      ∃ N : ℝ, ∃ η > (0:ℝ), Estimate s r K ε γ N η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
