module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Definition

/-! A bounded multiplier may break radial symmetry beyond a fixed fraction of the center distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology


def readWeighted (F : Frame) (w : Window) (ω g : Point 2 → ℝ) (J : Site → ℝ) (i : Fin 3) :=
  ∑ z ∈ box (F.extent w.L), J z * Source.Insertion.coefficient F w.a w.L i z *
    F.response w.u w.v z (cut w.f) ω g

structure Weight (F : Frame) (B : ℝ) (c : Point 2) (J : Site → ℝ) : Prop where
  bound : ∀ z, |J z| ≤ 1
  radial : ∀ z y, ‖F.position z‖ ≤ B*depth c/100 → ‖F.position y‖ ≤ B*depth c/100 →
    radius (F.position z) = radius (F.position y) → J z = J y

def Minor (F : Frame) (B : ℝ) (c : Point 2) (J : Site → ℝ) : Prop :=
  ∀ z, |J z| ≤ min 1 (‖F.position z‖/(B*depth c))

def Suitable (F : Frame) (B : ℝ) (c : Point 2) (J : Site → ℝ) : Prop :=
  Weight F B c J ∨ Minor F B c J

theorem Weight.one (F : Frame) (B : ℝ) (c : Point 2) :
    Weight F B c (fun _ => 1) := ⟨fun _ => (abs_one).le,fun _ _ _ _ _ => rfl⟩

theorem read_one (F : Frame) (w : Window) (ω g : Point 2 → ℝ) (i : Fin 3) :
    readWeighted F w ω g (fun _ => 1) i = read F w ω g i := by
  simp only [readWeighted,read,one_mul]

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def WeightedEstimate (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) (m : ℕ)
    (ε κ C K N ξ : ℝ) :=
  ∀ z, s.Valid z → (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    let M := s.depth z.L z.R z.j
    let F := s.frame r z.L z.R z.j
    let w := s.window r z.L z.R z.j
    ∀ B ρ L c x, Range B ρ L c x (r.b_f*M/100) →
      ∀ ω g, Shape B ρ L c ω → Test B x g →
      ∀ J, Suitable F B c J → ∀ i, Price m C K ε κ (s.size z) B ρ L c x (readWeighted F w ω g J i)

def Weighted (s : Scene hν hS hp) :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∃ C ≥ (1:ℝ), ∀ m : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ K ≥ (1:ℝ), ∃ N : ℝ, ∃ ξ > (0:ℝ), WeightedEstimate s r O m ε κ C K N ξ

theorem Weighted.general {s : Scene hν hS hp} (h : Weighted s) : General s := by
  obtain ⟨δ,hδ,C₀,hC₀,ε,hε,C,hC,h⟩ := h
  refine ⟨δ,hδ,C₀,hC₀,ε,hε,C,hC,fun m => ?_⟩
  obtain ⟨O,ho,hF,h⟩ := h m
  refine ⟨O,ho,hF,fun κ hk r hr => ?_⟩
  obtain ⟨K,hK,N,ξ,hξ,h⟩ := h κ hk r hr
  refine ⟨K,hK,N,ξ,hξ,?_⟩
  intro z hz hy hn hv M F w B ρ L c x hm ω g hs hg i
  rw [← read_one]
  exact h z hz hy hn hv B ρ L c x hm ω g hs hg _ (Or.inl (Weight.one ..)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
