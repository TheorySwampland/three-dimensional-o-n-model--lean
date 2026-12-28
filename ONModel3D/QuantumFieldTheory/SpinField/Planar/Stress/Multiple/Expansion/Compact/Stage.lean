module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Collection

/-! Uniform analytic charts for any finite list of scheduled stresses
and magnetic fields. The radii need not agree. -/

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

open Fixed.Gap (PointSource)
open Fixed.Shell.Visitor (Schedule)

variable {φ : ℕ → ℕ} {R : ℕ → Fin k → ℕ+} {C : ℝ}

/-- The diagonal stencil only reads entries on or above the diagonal. -/
private def mirrorUpper (A : Tensor) : Tensor := Matrix.of fun i j => A (min i j) (max i j)

private theorem mirrorUpper_symm (A : Tensor) : (mirrorUpper A).IsSymm := by
  ext i j
  simp only [mirrorUpper, Matrix.transpose_apply, Matrix.of_apply, min_comm j i, max_comm j i]

private theorem mirrorUpper_weight (A : Tensor) (i : Fin 3) (t : Bool) :
    weight (mirrorUpper A) i t = weight A i t := by
  have he : (axes i).1 ≤ (axes i).2 := by fin_cases i <;> decide
  simp only [weight, Matrix.trace, Matrix.diag_apply, mirrorUpper, Matrix.of_apply,
    min_self, max_self, min_eq_left he, max_eq_right he]

private theorem mirrorUpper_physical (A : Tensor) (b : Spacing) (u : ℕ+) :
    physical Δ B z b u (mirrorUpper A) = physical Δ B z b u A := by
  funext σ
  simp only [physical, stress, mirrorUpper_weight]

theorem scheduled_charts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hφ : Tendsto φ atTop atTop)
    (hs : ∀ i, Schedule Δ B z (mesh ∘ φ) (fun j => R j i) C)
    (A : Fin k → Tensor) (l : Fin m → Fin 2) :
    Fixed.Construction.Difference.HasCharts (mesh ∘ φ)
      (fun j => lattice ν z Δ B (mesh (φ j)) (R j) A l) := by
  let V : Fin (k+m) → PointSource φ := Fin.append
    (fun i => Fixed.Gap.PointSource.stress hφ (hs i) (mirrorUpper (A i)))
    (Fixed.Gap.PointSource.spin z φ ∘ l)
  let d : Fin (k+m) → ℝ := Fin.append (fun _ : Fin k => 3) (fun _ : Fin m => Δ)
  obtain ⟨E,hE,he⟩ := Fixed.Gap.PointSource.spin_power hν hS h ht
  have hp : ∀ i, (V i).Degree (d i) := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [V,d,Fin.append_left]
      exact Fixed.Gap.Compact.Active.stress_degree hφ (hs i) (mirrorUpper_symm (A i))
    | right i =>
      simp only [V,d,Fin.append_right]
      exact (he hφ (l i) 1).degree hE one_pos
  have hg : (fun j => lattice ν z Δ B (mesh (φ j)) (R j) A l) =
      Fixed.Gap.PointSource.reading ν V id := by
    funext j
    rw [lattice_word]
    unfold Fixed.Gap.PointSource.reading
    apply congrArg (fun X : Fin (k+m) → Observable => Transfer.productWord ν X)
    funext i
    cases i using Fin.addCases with
    | left i =>
      simp only [V, id_eq, Fin.append_left, Fixed.Gap.PointSource.stress, mirrorUpper_physical]
    | right i =>
      simp only [V, id_eq, Fin.append_right, Function.comp_apply]
      rfl
  rw [hg]
  exact Fixed.Gap.PointSource.reading_charts hν ht hφ hp id

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact
end
