module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Expand

/-! All magnetic differences, with no scheduled insertions, provide
the initial case for iterated endpoint expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter
open scoped Topology ContDiff

open Fixed Fixed.Construction
open NonGaussian Scaling MeasureTheory QFTInfra.Field.CorrelationFunction
open Fixed.Construction.ContactGrid
open Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Fixed.Shell.Visitor (physical labels sites points width)
open Insertion.Radial (dir)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {m n k : ℕ} {a : ℕ → Spacing}

theorem magnetic_matched (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective y) :
    Matched a (fun j v => (z (a j)).val ^ m * spinMoment ν l v) (K m l) y := by
  have hc := (Transfer.spin_cutFamily hν hS h ha l).hasCharts ha
  have hu := Transfer.spin_analytic hν hS h l
  have he : Fixed.Construction.Difference.Converges a
      (fun j v => (z (a j)).val ^ m * spinMoment ν l v) [] 1 (K m l) := by
    intro u v hv hv'
    rw [one_mul]
    exact spinKernelLimit_of_conformal hν hS h m l v hv a ha u hv'
  refine ⟨hu y hy, ?_⟩
  intro I u hu'
  have ht := he.all ha (fun p hp => (hu p hp).contDiffAt.contDiffWithinAt)
    (fun _ _ => hc.locallyBounded ha _) I u y hy hu'
  rw [one_mul] at ht
  exact ht

def stressWord (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (R : Fin k → ℕ+)
    (A : Fin k → Tensor) (x : Fin k → Site) : Observable :=
  fun σ => ∏ i, physical Δ B z b (R i) (A i) (QFTInfra.LatticeMaximalCorrelation.translate (x i) σ)

theorem stressWord_bounded (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (R : Fin k → ℕ+)
    (A : Fin k → Tensor) (x : Fin k → Site) :
    IsBoundedObservable (stressWord Δ B z b R A x) :=
  IsBoundedObservable.prod _ fun _ => (IsBoundedObservable.of_continuous
    (Shell.Visitor.physical_continuous ..)).translate _

def observed (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (b : Spacing) (R : Fin k → ℕ+) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    (x : Fin k → Site) (y : Fin m → Site) : ℝ :=
  Gap.pairing ν (stressWord Δ B z b R A x) (spinWord z b l y)

theorem observed_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (b : Spacing) (R : Fin 0 → ℕ+) (A : Fin 0 → Tensor) (l : Fin m → Fin 2)
    (x : Fin 0 → Site) (y : Fin m → Site) :
    observed ν z Δ B b R A l x y = (z b).val ^ m * spinMoment ν l y := by
  rw [← Transfer.productWord_magnetic]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [stressWord, Fin.prod_univ_zero, one_mul, Transfer.magnetic, spinWord,
    QFTInfra.LatticeMaximalCorrelation.translate, add_zero]

theorem observed_succ (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (b : Spacing) (R : Fin (k+1) → ℕ+) (A : Fin (k+1) → Tensor) (l : Fin m → Fin 2)
    (x : Fin (k+1) → Site) (y : Fin m → Site) :
    observed ν z Δ B b R A l x y =
      ∑ i : Insertion.Radial.Index,
        Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (Gap.spread b (R 0)).val) (A 0) i *
          observed ν z Δ B b (Fin.tail R) (Fin.tail A) (labels l i)
            (Fin.tail x) (sites (R 0) (x 0,y) i) := by
  have he : stressWord Δ B z b R A x =
      fun σ => stressWord Δ B z b (Fin.tail R) (Fin.tail A) (Fin.tail x) σ *
        physical Δ B z b (R 0) (A 0) (QFTInfra.LatticeMaximalCorrelation.translate (x 0) σ) := by
    funext σ
    simp only [stressWord, Fin.prod_univ_succ, Fin.tail]
    rw [mul_comm]
  rw [observed, he]
  exact Gap.Compact.physical_pairing ν z Δ B b _ _ _ _ _ (stressWord_bounded ..)

def lattice (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (b : Spacing) (R : Fin k → ℕ+) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    (v : Fin (k+m) → Site) : ℝ :=
  observed ν z Δ B b R A l (v ∘ Fin.castAdd m) (v ∘ Fin.natAdd k)

theorem lattice_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (b : Spacing) (R : Fin k → ℕ+) (A : Fin k → Tensor) (l : Fin m → Fin 2) :
    lattice ν z Δ B b R A l =
      Transfer.productWord ν (Fin.append (fun i => physical Δ B z b (R i) (A i))
        (Transfer.magnetic z b l)) := by
  funext v
  apply integral_congr_ae
  filter_upwards with σ
  simp only [stressWord, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Transfer.magnetic,
    spinWord, QFTInfra.LatticeMaximalCorrelation.translate, Function.comp_apply, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
