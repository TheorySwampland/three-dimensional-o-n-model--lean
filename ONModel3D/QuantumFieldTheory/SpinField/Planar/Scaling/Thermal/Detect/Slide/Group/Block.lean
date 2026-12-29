module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair

/-! Deleted sets of bonds with local tests, and their motion under
translations and reflections, in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def value (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Block) : Observable :=
  fun σ => Door.factor β ν B.bonds σ * B.test σ

theorem continuous_value (B : Block) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (value β ν B) :=
  (Door.continuous_factor ν _).mul B.continuous

theorem depends_value (B : Block) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn (value β ν B) (B.sites : Set Site) := by
  intro σ τ h
  exact congrArg₂ (· * ·) (Door.factor_depends ν B.endpoints h) (B.depends h)

theorem value_move (hν : Row β ν)
    (B : Block) (x : Site) (σ : SpinConfiguration 2) :
    value β ν (B.move x) σ = value β ν B (moveSpin x σ) := by
  rw [value,value,Door.factor_translate hν]
  rfl

theorem value_reflect (hν : Row β ν)
    (B : Block) (i : Fin 3) (h : ℤ) (σ : SpinConfiguration 2) :
    value β ν (B.reflect i h) σ = value β ν B (σ ∘ (Normal.axis i).mirror (2*h)) := by
  rw [Normal.axis_mirror,value,value]
  exact congrArg₂ (· * ·) (Door.factor_reflect hν i (2*h) B.bonds σ).symm rfl

variable {K : Type} [Fintype K]

def word (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block) : Observable :=
  fun σ => ∏ k, value β ν (B k) σ

theorem continuous_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block) :
    Continuous (word β ν B) :=
  continuous_finsetProd _ (fun k _ => continuous_value (B k) ν)

theorem depends_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block)
    {S : Set Site} (hs : ∀ k, ∀ x ∈ (B k).sites, x ∈ S) :
    DependsOn (word β ν B) S := by
  intro σ τ h
  exact Finset.prod_congr rfl fun k _ =>
    depends_value (B k) ν (fun x hx => h _ (hs k x hx))

theorem finite_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block) :
    ∃ S : Finset Site, DependsOn (word β ν B) (S : Set Site) := by
  refine ⟨Finset.univ.biUnion (fun k => (B k).sites),depends_word ν B ?_⟩
  exact fun k _ hx => Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
