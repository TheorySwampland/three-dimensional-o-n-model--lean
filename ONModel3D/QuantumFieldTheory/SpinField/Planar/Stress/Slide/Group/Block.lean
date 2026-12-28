module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair

/-!
# Transporting a deleted set of bonds and its local test

Each block carries a normalized deletion density and a continuous test
of modulus at most one. Moving the block moves both pieces together.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

structure Block where
  bonds : Finset LatticeBond
  sites : Finset Site
  test : Observable
  endpoints : ∀ e ∈ bonds, e.1 ∈ sites ∧ target e ∈ sites
  continuous : Continuous test
  depends : DependsOn test (sites : Set Site)
  bounded : ∀ σ, |test σ| ≤ 1

namespace Block

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Block) : Observable :=
  fun σ => Door.factor ν B.bonds σ * B.test σ

theorem continuous_value (B : Block) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (B.value ν) :=
  (Door.continuous_factor ν _).mul B.continuous

theorem depends_value (B : Block) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn (B.value ν) (B.sites : Set Site) := by
  intro σ τ h
  exact congrArg₂ (· * ·) (Door.factor_depends ν B.endpoints h) (B.depends h)

def push (B : Block) {f : Site → Site} (hf : OrderedPhase.Wall.MapsBonds f) : Block where
  bonds := Door.push hf B.bonds
  sites := B.sites.image f
  test σ := B.test (σ ∘ f)
  endpoints := Door.push_endpoints hf B.endpoints
  continuous := B.continuous.comp (continuous_pi fun x => continuous_apply (f x))
  depends := by
    intro σ τ h
    exact B.depends fun x hx => h _ (Finset.mem_image_of_mem _ hx)
  bounded σ := B.bounded _

def move (B : Block) (x : Site) : Block := B.push (Door.shift_mapsBonds x)

def reflect (B : Block) (i : Fin 3) (h : ℤ) : Block :=
  B.push (OrderedPhase.Wall.axisReflection_mapsBonds i (2*h))

theorem value_move (hν : IsFreeBoundaryState betaChi ν)
    (B : Block) (x : Site) (σ : SpinConfiguration 2) :
    (B.move x).value ν σ = B.value ν (moveSpin x σ) := by
  rw [value,value,Door.factor_translate hν]
  rfl

theorem value_reflect (hν : IsFreeBoundaryState betaChi ν)
    (B : Block) (i : Fin 3) (h : ℤ) (σ : SpinConfiguration 2) :
    (B.reflect i h).value ν σ = B.value ν (σ ∘ (Normal.axis i).mirror (2*h)) := by
  rw [Normal.axis_mirror,value,value]
  exact congrArg₂ (· * ·) (Door.factor_reflect hν i (2*h) B.bonds σ).symm rfl

theorem move_sites (B : Block) (x : Site) :
    (B.move x).sites = B.sites.image (x + ·) := rfl

theorem reflect_sites (B : Block) (i : Fin 3) (h : ℤ) :
    (B.reflect i h).sites = B.sites.image ((Normal.axis i).mirror (2*h)) := by
  rw [Normal.axis_mirror]
  rfl

end Block

variable {K : Type} [Fintype K]

def word (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block) : Observable :=
  fun σ => ∏ k, (B k).value ν σ

theorem continuous_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block) :
    Continuous (word ν B) :=
  continuous_finsetProd _ (fun k _ => (B k).continuous_value ν)

theorem depends_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block)
    {S : Set Site} (hs : ∀ k, ∀ x ∈ (B k).sites, x ∈ S) :
    DependsOn (word ν B) S := by
  intro σ τ h
  exact Finset.prod_congr rfl fun k _ =>
    (B k).depends_value ν (fun x hx => h _ (hs k x hx))

theorem finite_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : K → Block) :
    ∃ S : Finset Site, DependsOn (word ν B) (S : Set Site) := by
  refine ⟨Finset.univ.biUnion (fun k => (B k).sites),depends_word ν B ?_⟩
  exact fun k _ hx => Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
