module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical

/-!
# Charts for one scheduled stress and one local source

Only the active stress is put on a shrinking schedule. The remaining
slots are assigned magnetic readings. The shell estimate is extended
from the symmetric unit ball by homogeneity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Shell.Visitor (Schedule UnitTest)

variable {R : ℕ → ℕ+} {C : ℝ}

theorem stress_degree (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hA : A.IsSymm) :
    (PointSource.stress hn hs A).Degree 3 := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i : Fin 3 × Fin 3 => |A i.1 i.2|)).bddAbove
  let E := max 1 D
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hU : UnitTest (E⁻¹ • A) := by
    refine ⟨?_, fun i j => ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_smul, hA.eq]
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hE),
      inv_mul_le_iff₀ hE, mul_one]
    exact (hD (Set.mem_range_self (i, j))).trans (le_max_right _ _)
  have hp := PointSource.stress_power hn hs hU 1
  have he (j) : (PointSource.stress hn hs A).X j =
      E • (PointSource.stress hn hs (E⁻¹ • A)).X j := by
    funext σ
    simp only [PointSource.stress, physical, Stress.stress, weight_smul, Pi.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    field_simp
  have hc := hs.positive
  refine PointSource.Power.degree (B := E * (2*C)) (r := 1) ?_ (by positivity) one_pos
  intro u hu hu'
  filter_upwards [hp u hu hu'] with j hj
  rw [he, prediction_smul, abs_of_pos hE, mul_assoc]
  exact mul_le_mul_of_nonneg_left hj hE.le

/-- Simultaneously translate the source, the stress and every magnetic point. -/
def full (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (j : ℕ) (r : ℕ+) : (Fin (m+2) → Site) → ℝ :=
  Transfer.productWord ν (Fin.cons (Z.X j) (Fin.cons (physical Δ B z (mesh (n j)) r A)
    (Transfer.magnetic z (mesh (n j)) l)))

theorem full_charts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hA : A.IsSymm) (l : Fin m → Fin 2) :
    Difference.HasCharts (mesh ∘ n) (fun j => full ν Z z Δ B A l j (R j)) := by
  let V : Fin (m+2) → PointSource n := Fin.cons Z.source
    (Fin.cons (PointSource.stress hn hs A) (PointSource.spin z n ∘ l))
  let d : Fin (m+2) → ℝ := Fin.cons p (Fin.cons 3 (fun _ => Δ))
  obtain ⟨E, hE, he⟩ := PointSource.spin_power hν hS h ht
  have hp : ∀ i, (V i).Degree (d i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hd.source
    | succ i =>
      cases i using Fin.cases with
      | zero => exact stress_degree hn hs hA
      | succ i => exact (he hn (l i) 1).degree hE one_pos
  have hg : (fun j => full ν Z z Δ B A l j (R j)) = PointSource.reading ν V id := by
    funext j
    unfold full PointSource.reading
    apply congrArg (fun X : Fin (m+2) → Observable => Transfer.productWord ν X)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> rfl
  rw [hg]
  exact PointSource.reading_charts hν ht hn hp id

theorem full_pin (ν : ProbabilityMeasure (SpinConfiguration 2)) (Z : Local c n)
    (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2) (t : ℝ)
    (j : ℕ) (u : Site) (v : Fin m → Site) :
    full ν Z z Δ B A l j (Shell.Visitor.width t (mesh (n j))) (Fin.cons 0 (Fin.cons u v)) =
      pin ν Z z Δ B A l t j u v := by
  apply integral_congr_ae
  filter_upwards with σ
  have ht : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
    funext w
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp only [read, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ht,
    Transfer.magnetic, spinWord, QFTInfra.LatticeMaximalCorrelation.translate, add_zero,
    Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Active
end
