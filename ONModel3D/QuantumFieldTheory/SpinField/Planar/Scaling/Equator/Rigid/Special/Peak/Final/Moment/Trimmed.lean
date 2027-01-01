module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Weight

/-! Localize both large gates simultaneously in the small-curvature expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def shrink (w : Window) (ℓ : ℝ) : Window := {w with L := ℓ, f := ℓ}

def TrimmedEstimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) (m : ℕ)
    (P K N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ∈ Icc (1/2:ℝ) 10, ∀ L c x, Range B 1 L c x (r.b_f*M/100) →
      ∀ ℓ ≥ (10^4:ℝ), ℓ^2 ≤ L → ‖c‖ ≤ ℓ/10^4 → ‖x‖ ≤ ℓ/10^4 →
      ∀ ω g, Shape B 1 L c ω → Test B x g → ∀ i,
        |read F w ω g i - read F (shrink w ℓ) ω g i| ≤ K*(s.size z)^2*L^P/ℓ^m

def TrimmedAt (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ P ≥ (1:ℝ),
    ∀ m : ℕ, ∃ δ ∈ Ioc (0:ℝ) 1, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), TrimmedEstimate s r O m P K N ξ

def WeightedAt (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∀ m : ℕ, ∃ δ ∈ Ioc (0:ℝ) 1, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), WeightedEstimate s r O m ε κ C K N ξ

def GeneralAt (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∀ m : ℕ, ∃ δ ∈ Ioc (0:ℝ) 1, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), Estimate s r O m ε κ C K N ξ

theorem WeightedAt.general {s : Scene hν hS hp} (h : WeightedAt s) : GeneralAt s := by
  obtain ⟨C₀,hC₀,ε,hε,C,hC,h⟩ := h
  refine ⟨C₀,hC₀,ε,hε,C,hC,fun m => ?_⟩
  obtain ⟨δ,hδ,O,ho,hF,h⟩ := h m
  refine ⟨δ,hδ,O,ho,hF,fun κ hk r hr => ?_⟩
  obtain ⟨K,hK,N,ξ,hξ,h⟩ := h κ hk r hr
  refine ⟨K,hK,N,ξ,hξ,?_⟩
  intro z hz hy hn hv M F w B ρ L c x hm ω g hs hg i
  rw [← read_one]
  exact h z hz hy hn hv B ρ L c x hm ω g hs hg _ (Or.inl (Weight.one ..)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
