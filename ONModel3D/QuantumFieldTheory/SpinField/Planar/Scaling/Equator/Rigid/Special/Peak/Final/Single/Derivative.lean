module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Source

/-! The moving cutoff at infinity only needs a first variation of the separated covariance. -/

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

def LocalSourceD (F : Frame) (w : Window) (t σ : ℝ) (c d : Point 2) (B L H : ℝ) :=
  let f := F.source (window w d) (length t σ c)
  PositiveSource f B ∧
  (∀ y, ‖y‖ ≤ 1 → |f y - f 0| ≤ H*‖y‖^(1/2:ℝ)) ∧
  |length t σ c 0| ≤ L ∧
  ∀ J ≥ (1:ℝ), ∀ g, Test J g → ∃ u v, Increment u ∧ Increment v ∧
    driveTest F f (length t σ c) g = (H*J) • (u-v)

def GeometricOuter (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
  ∀ r : Rates, s.Room r δ C₀ → ∀ γ ∈ Ioc (0:ℝ) (δ*r.b_f),
    ∃ N : ℝ, ∃ η > (0:ℝ), ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      let M := s.depth z.L z.R z.j
      let F := s.frame r z.L z.R z.j
      let w := s.window r z.L z.R z.j
      ∀ t ∈ Icc (0:ℝ) (1+3*γ*M), ∀ σ ∈ Icc (exp (-(γ*M))) (exp (γ*M)),
        ∀ c, ‖c‖ ≤ exp (γ*M) → ∀ d, ‖d‖ ≤ exp (γ*M) →
          LocalSourceD F w t σ c d B (M/2) (K*exp (K*γ*M))

def response (F : Frame) (w : Window) (t σ : ℝ) (c d y : Point 2) (g : Point 2 → ℝ) :=
  deriv (fun r : ℝ =>
    let ω := length t σ c + r • g
    let f := F.source (window w d) ω
    cov F f (F.insert w.u 0 f ω) (F.point y)) 0

def Outer (s : Scene hν hS hp) (r : Rates) (K γ N η : ℝ) :=
  ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ t ∈ Icc (0:ℝ) (1+3*γ*M), ∀ σ ∈ Icc (exp (-(γ*M))) (exp (γ*M)),
      ∀ c, ‖c‖ ≤ exp (γ*M) → ∀ d, ‖d‖ ≤ exp (γ*M) → ∀ y, 1 ≤ ‖y‖ → ∀ J ≥ (1:ℝ), ∀ g, Test J g →
        |response F w t σ c d y g| ≤ K*s.size z*exp (K*γ*M)*J

def Target (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∀ r : Rates, s.Room r δ C₀ →
    ∀ γ ∈ Ioc (0:ℝ) (δ*r.b_f), ∃ N : ℝ, ∃ η > (0:ℝ),
      Estimate s r K γ N η ∧ Outer s r K γ N η

theorem Target.general {s : Scene hν hS hp} (h : Target s) : General s := by
  obtain ⟨δ,hδ,C,hC,K,hK,hh⟩ := h
  refine ⟨δ,hδ,C,hC,K,hK,fun r hr γ hγ => ?_⟩
  obtain ⟨N,η,hη,h₀,_⟩ := hh r hr γ hγ
  exact ⟨N,η,hη,h₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
