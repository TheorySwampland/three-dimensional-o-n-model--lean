module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Curve

/-! Uniform probe approximation survives a contraction that relabels
probes, and therefore also the differentiated cut-line operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter
open scoped Topology

theorem Approximable.operator {X ι : Type*} [TopologicalSpace X] {H : X → Type*}
    [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {V : ∀ x, ι → H x} {U : ∀ x, H x} (h : Approximable V U)
    (A : ∀ x, H x →L[ℂ] H x) (hb : ∀ x, ‖A x‖ ≤ 1)
    (hmove : ∃ φ : ι → ι, ∀ x i, A x (V x i) = V x (φ i)) :
    Approximable V (fun x => A x (U x)) := by
  obtain ⟨φ, hφ⟩ := hmove
  intro x ε hε
  obtain ⟨a, ha⟩ := h x ε hε
  refine ⟨a.mapDomain φ, ha.mono fun y hy => ?_⟩
  have he : Finsupp.linearCombination ℂ (V y) (a.mapDomain φ) =
      A y (Finsupp.linearCombination ℂ (V y) a) := by
    rw [Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      Function.comp_apply, hφ]
  change ‖A y (U y) - Finsupp.linearCombination ℂ (V y) (a.mapDomain φ)‖ ≤ ε
  rw [he, ← map_sub]
  exact ((A y).le_of_opNorm_le (hb y) _).trans (by simpa only [one_mul] using hy)

theorem Approximable.differential {X : Type*} [TopologicalSpace X] {Q : X → FieldLaw 2}
    {B : ∀ x, Reflection (Q x)} {U : ∀ x, (B x).Space} {D δ : ℝ}
    (h : Approximable (fun x => (B x).vector) U)
    (hb : ∀ x, ‖U x‖ ≤ D) (i : Fin 3) (hδ : 0 < δ) :
    Approximable (fun x => (B x).vector) (fun x => Plate.differential (B x) i δ (U x)) := by
  have hcurve (s : ℝ) (hs : |s| < δ) :
      Approximable (fun x => (B x).vector) (fun x => (curve (B x) i δ s).adjoint (U x)) := by
    refine h.operator (fun x => (curve (B x) i δ s).adjoint) (fun x => ?_) ?_
    · rw [ContinuousLinearMap.adjoint.norm_map]
      exact Rotation.physical_bound ((B x).mirrors.axis 0) (B x).mirrors (Rotation.cutLine 0 i δ s)
    · obtain ⟨φ, hφ⟩ := adjoint_move i hs
      exact ⟨φ, fun x p => hφ (Q x) (B x) p⟩
  apply Approximable.of_uniform
  intro ε hε
  let C := 2 * (2/δ) / δ
  let M := |D| + 1
  let s := min (δ/2) (ε / (C*M))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hM : 0 < M := lt_of_le_of_lt (abs_nonneg D) (lt_add_one _)
  have hs : 0 < s := lt_min (half_pos hδ) (div_pos hε (mul_pos hC hM))
  have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsa : |s| < δ := (abs_of_pos hs).symm ▸ hsδ
  have hzero : |(0 : ℝ)| < δ := by simpa only [abs_zero] using hδ
  refine ⟨fun x => (s⁻¹ : ℂ) • ((curve (B x) i δ s).adjoint (U x) -
    (curve (B x) i δ 0).adjoint (U x)), ((hcurve s hsa).sub (hcurve 0 hzero)).smul _, fun x => ?_⟩
  have hUM : ‖U x‖ ≤ M :=
    (hb x).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
  calc
    _ ≤ C*s*‖U x‖ := differential_error (B x) i hs hsδ (U x)
    _ ≤ C*s*M := mul_le_mul_of_nonneg_left hUM (mul_nonneg hC.le hs.le)
    _ ≤ ε := by
      have hε' := (le_div_iff₀ (mul_pos hC hM)).mp (min_le_right (δ/2) (ε/(C*M)))
      simpa only [s, mul_left_comm C, mul_assoc] using hε'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
