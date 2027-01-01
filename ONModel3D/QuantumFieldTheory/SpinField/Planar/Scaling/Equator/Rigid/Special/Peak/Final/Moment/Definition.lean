module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Moment

/-! Test the physical two-hole derivative in moving units, keeping the source and the sensor centers separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

def read (F : Frame) (w : Window) (ω g : Point 2 → ℝ) (i : Fin 3) : ℝ :=
  ∑ z ∈ box (F.extent w.L), Source.Insertion.coefficient F w.a w.L i z *
    F.response w.u w.v z (cut w.f) ω g

def depth (x : Point 2) := 1 + ‖x‖

structure Test (B : ℝ) (x : Point 2) (g : Point 2 → ℝ) : Prop where
  localized : Function.support g ⊆ Metric.closedBall (B • x) B
  bounded : ∀ y, |g y| ≤ 1
  smooth : ∀ y z, |g y - g z| ≤ (dist y z / B)^(1/8:ℝ)

def level (B ρ L : ℝ) (c y : Point 2) :=
  log B - log ρ + log (1 + radius (B⁻¹ • y - c)^2 / (4*L^2))

structure Shape (B ρ L : ℝ) (c : Point 2) (ω : Point 2 → ℝ) : Prop where
  height : ∀ y, |ω y - level B ρ L c y| ≤ 1
  smooth : ∀ y z, dist y z ≤ B → |ω y - ω z| ≤ 10 * (dist y z / B)^(1/8:ℝ)

structure Range (B ρ L : ℝ) (c x : Point 2) (m : ℝ) : Prop where
  positive : 0 < B
  unit : ρ ∈ Ioc (0:ℝ) 1
  size : 1 ≤ L
  lower : ρ/2 ≤ B
  small : |log B| ≤ m
  narrow : -log ρ ≤ m
  wide : log L ≤ m
  center : log (depth c) ≤ m
  support : log (depth x) ≤ m

def scale (a B ρ L κ C : ℝ) :=
  a^2 * (B^2)⁻¹ * ρ^(11/5:ℝ) * (B^κ+B^(-κ)) * (C*L^C)

def Price (m : ℕ) (C K ε κ a B ρ L : ℝ) (c x : Point 2) (v : ℝ) : Prop :=
  let U := scale a B ρ L κ C
  |v| ≤ K * U * (depth c)^(-3-ε) ∧
  |v| ≤ K * U * (depth c)^C * (depth x)^(-(5/2:ℝ)) ∧
  (ρ = 1 → min ‖c‖ ‖x-c‖ ≤ 5*L →
    |v| ≤ K * U * ((depth c)*(depth x))^C / min (depth x) L ^ m)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def Estimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) (m : ℕ)
    (ε κ C K N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ρ L c x, Range B ρ L c x (r.b_f*M/100) →
      ∀ ω g, Shape B ρ L c ω → Test B x g →
      ∀ i, Price m C K ε κ (s.size z) B ρ L c x (read F w ω g i)

def General (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∀ m : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), Estimate s r O m ε κ C K N ξ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
