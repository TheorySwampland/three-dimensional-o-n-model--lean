module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Reflection

/-! # Half-space monomials and their one-sided translates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate


open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {ν : Grid.Law} {t : Fin 3}

@[simp] theorem evaluate_nil (σ : SpinConfiguration 2) : evaluate [] σ = 1 := rfl

theorem evaluate_cons (a : Letter) (L : List Letter) (σ : SpinConfiguration 2) :
    evaluate (a :: L) σ = (σ a.2).val a.1 * evaluate L σ := rfl

theorem evaluate_continuous (L : List Letter) : Continuous (evaluate L) := by
  induction L with
  | nil => exact continuous_const
  | cons a L ih =>
    exact (((EuclideanSpace.proj a.1).continuous.comp (StatisticalMechanics.PhaseDiagram.continuous_spin 2 a.2))).mul ih

theorem evaluate_le (L : List Letter) (σ : SpinConfiguration 2) : ‖evaluate L σ‖ ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [evaluate_cons, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ih
    exact (PiLp.norm_apply_le (σ a.2).val a.1).trans_eq (norm_eq_of_mem_sphere (σ a.2))

namespace HalfWord

theorem ext {w z : HalfWord t} (h : w.letters = z.letters) : w = z := by
  cases w
  cases z
  congr

def sites (w : HalfWord t) := (w.letters.map Prod.snd).toFinset

theorem sites_safe (w : HalfWord t) (v : Site) (hv : v ∈ w.sites) : 0 ≤ v t := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact w.safe a ha

theorem read_local (w : HalfWord t) : DependsOn w.read (w.sites : Set Site) := by
  intro σ τ he
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  rw [he a.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))]

theorem continuous_read (w : HalfWord t) : Continuous w.read :=
  evaluate_continuous _

@[simp] theorem read_empty (σ : SpinConfiguration 2) : (empty t).read σ = 1 := rfl

theorem read_insert (w : HalfWord t) (i : Fin 2) (σ : SpinConfiguration 2) :
    (w.insert i).read σ = (σ 0).val i * w.read σ := rfl

theorem read_shift (w : HalfWord t) (v : Site) (hv : 0 ≤ v t) (σ : SpinConfiguration 2) :
    (w.shift v hv).read σ = w.read (moveSpin v σ) := by
  simp only [read, evaluate, shift, List.map_map, Function.comp_def, moveSpin]

theorem shift_zero (w : HalfWord t) (h : 0 ≤ (0 : Site) t) :
    w.shift 0 h = w := by
  apply ext
  simp [shift]

theorem shift_empty (v : Site) (h : 0 ≤ v t) : (empty t).shift v h = empty t := by
  apply ext
  simp [shift, empty]

theorem shift_add (w : HalfWord t) (v u : Site) (hv : 0 ≤ v t) (hu : 0 ≤ u t)
    (h : 0 ≤ (v + u) t) :
    (w.shift u hu).shift v hv = w.shift (v + u) h := by
  apply ext
  simp only [shift, List.map_map, Function.comp_def, add_assoc]

end HalfWord

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
