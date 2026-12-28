module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Approximate

/-! Test a finite magnetic score against each cell of a report
on the distant angles. Only the report is passed to weak limits.
The score selected by that report has a common continuum test. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {H R : ι → Set Site} {h : Realizes ν S p u Q}
  {I Ω : Type*} [MeasurableSpace Ω] {g : I → Annulus t} {B D : ι → Set Site}
  {ρ η : ι → Measure Spin} {M N : Measure Ω} {x : Ω → I → ℝ}
  {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {q : ι → Spin → α} {F : α → Decision I} {Y : α → Ω → ℝ}

def CellLimit (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (ρ : ι → Measure Spin) (M : Measure Ω) (x : Ω → I → ℝ)
    (q : ι → Spin → α) (Y : α → Ω → ℝ) : Prop :=
  ∀ (a : α) (F : Decision I),
    Tendsto (fun i => ∫ σ in {σ | q i σ = a}, (F.pull g).lattice h (j i) σ ∂ρ i) l
      (𝓝 (∫ ω, F.read (x ω) * Y a ω ∂M))

def Allocation (Y : α → Ω → ℝ) : Prop :=
  (∀ a, Measurable (Y a)) ∧ (∀ a ω, Y a ω ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ ω, ∑ a, Y a ω ≤ 1

def Panel (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (B : ι → Set Site) (ρ η : ι → Measure Spin) (M N : Measure Ω) (x : Ω → I → ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : ι → Spin → α), (∀ i, Measurable (q i)) → (∀ᶠ i in l, DependsOn (q i) (B i)) →
    ∃ Y, Allocation Y ∧ CellLimit h l j g ρ M x q Y ∧ CellLimit h l j g η N x q Y

variable [∀ i, IsFiniteMeasure (ρ i)] [IsFiniteMeasure M]

theorem CellLimit.switched_limit (hc : CellLimit h l j g ρ M x q Y)
    (hS : IsRawField S) (hx : Measurable x) (hq : ∀ i, Measurable (q i))
    (hy : Allocation Y) (F : α → Decision I) :
    Tendsto (fun i => ∫ σ, switched h j g q F i σ ∂ρ i) l
      (𝓝 (∫ ω, ∑ a, (F a).read (x ω) * Y a ω ∂M)) := by
  have hi (a : α) (_ : a ∈ Finset.univ) :
      Integrable (fun ω => (F a).read (x ω) * Y a ω) M := by
    refine .of_bound (((F a).measurable.comp hx).mul
      (hy.1 a)).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ((F a).bound _).1 (hy.2.1 a ω).1)]
    exact (mul_le_of_le_one_right ((F a).bound _).1 (hy.2.1 a ω).2).trans ((F a).bound _).2
  rw [integral_finsetSum _ hi]
  refine (tendsto_finsetSum Finset.univ fun a _ => hc a (F a)).congr fun i => ?_
  exact (switched_integral h hS hq i _).symm

variable [∀ i, IsFiniteMeasure (η i)] [IsFiniteMeasure N]

theorem Panel.projects (hp : Panel h l j g B ρ η M N x) (hS : IsRawField S)
    (hx : Measurable x) (hq : ∀ i, Measurable (q i)) (hb : ∀ᶠ i in l, DependsOn (q i) (B i))
    (F : α → Decision I) : Projects l ρ η M N (switched h j g q F) := by
  obtain ⟨Y,hy,h₁,h₂⟩ := hp _ q hq hb
  refine ⟨_,Finset.measurable_fun_sum _ (fun a _ => ((F a).measurable.comp hx).mul (hy.1 a)),
    fun ω => ?_,h₁.switched_limit hS hx hq hy F,h₂.switched_limit hS hx hq hy F⟩
  exact ⟨Finset.sum_nonneg fun a _ => mul_nonneg ((F a).bound _).1 (hy.2.1 a ω).1,
    (Finset.sum_le_sum fun a _ => mul_le_of_le_one_left (hy.2.1 a ω).1
      ((F a).bound _).2).trans (hy.2.2 ω)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
