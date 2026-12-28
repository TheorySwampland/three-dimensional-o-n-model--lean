module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.MixSteps
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Barycenter

/-! On one side of the wall, each sector is tested separately.
A common weak limit of the remote angular report and coverage by
the continuum sectors give the reverse comparison. -/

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
  {Γ : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {w : ProbabilityMeasure Γ} {V : ι → Γ → ProbabilityMeasure Spin}
  {A : Γ → ProbabilityMeasure Ω}

theorem CellLimit.mixture (w : ProbabilityMeasure Γ) (hS : IsRawField S)
    (hx : Measurable x) (hq : ∀ i, Measurable (q i)) (hy : Allocation Y)
    (hv : ∀ k, CellLimit h l j g (fun i => (V i k).toMeasure) (A k).toMeasure x q Y) :
    CellLimit h l j g (fun i => mix w (V i)) (barycenter w A) x q Y := by
  intro a F
  let Z := fun i => {σ | q i σ = a}.indicator ((F.pull g).lattice h (j i))
  have he (i) : MeasurableSet {σ | q i σ = a} := hq i (measurableSet_singleton a)
  have hz (i) : Valid (Z i) := (lattice_valid h hS (F.pull g) _).mask (he i)
  have hm : Measurable (fun ω => F.read (x ω) * Y a ω) :=
    (F.measurable.comp hx).mul (hy.1 a)
  have hb (ω) : F.read (x ω) * Y a ω ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨mul_nonneg (F.bound _).1 (hy.2.1 _ _).1,
      (mul_le_of_le_one_right (F.bound _).1 (hy.2.1 _ _).2).trans (F.bound _).2⟩
  have ht (k) : Tendsto (fun i => ∫ σ, Z i σ ∂(V i k).toMeasure) l
      (𝓝 (∫ ω, F.read (x ω) * Y a ω ∂(A k).toMeasure)) :=
    (hv k a F).congr fun i => (integral_indicator (he i)).symm
  exact (barycenter_limit w hz hm hb ht).congr fun i => integral_indicator (he i)

def Shared (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ) (g : I → Annulus t)
    (B : ι → Set Site) (ρ : ι → Measure Spin) (V : ι → Γ → ProbabilityMeasure Spin)
    (M : Measure Ω) (A : Γ → ProbabilityMeasure Ω) (x : Ω → I → ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (q : ι → Spin → α), (∀ i, Measurable (q i)) → (∀ᶠ i in l, DependsOn (q i) (B i)) →
    ∃ Y, Allocation Y ∧ CellLimit h l j g ρ M x q Y ∧
      ∀ k, CellLimit h l j g (fun i => (V i k).toMeasure) (A k).toMeasure x q Y

theorem Shared.panel (hs : Shared h l j g B ρ V M A x) (hS : IsRawField S)
    (hx : Measurable x) (w : ProbabilityMeasure Γ) :
    Panel h l j g B ρ (fun i => mix w (V i)) M (barycenter w A) x := by
  intro α _ _ _ q hq hb
  obtain ⟨Y,hy,h₁,h₂⟩ := hs _ q hq hb
  exact ⟨Y,hy,h₁,CellLimit.mixture w hS hx hq hy h₂⟩

theorem Shared.compare [∀ i, IsProbabilityMeasure (ρ i)] [IsFiniteMeasure M] [l.NeBot]
    (hs : Shared h l j g B ρ V M A x) (hS : IsRawField S) (hx : Measurable x)
    (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hc : ∀ E, MeasurableSet E → (∀ k, (A k).toMeasure E = 0) → M E = 0)
    (hd : ∀ k, StepDensity h l j g B D ρ (fun i => (V i k).toMeasure)) :
    Mutual l D (fun i => mix w (V i)) ρ :=
  ((hs.panel hS hx w).compare hS hx (barycenter_ac hw hc)
    (StepDensity.mixture hw hd)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
