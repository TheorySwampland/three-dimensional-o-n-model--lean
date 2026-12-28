module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Mode

/-!
# Every limit of the bond is a radial vector of energy two

The reading above a plane extends to all exterior words by analyticity.
The decay of the limit kernel at large distances then fixes the energy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress.Geometry
open Stress (magneticExtension magneticExtension_conformal magneticExtension_spin)
open Stress.Insertion.Radial (flow vector_eq_state boundedOrbit UnitRadius Word inv_twice)
open Stress.Multiple.Expansion (Mode)
open Stress.Shear.Positive (Magnetic outside)
open Current.Lattice.Bound (IsLimit)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ s : ℝ} {α : ℕ → Spacing} {G : Mixed}

theorem word_outer (b : Word) : b.outer ∈ Outer b.length := ⟨b.outer_distinct, b.outside⟩

theorem vector_outer (K : Kernel 2) (Δ : ℝ) (b : Word) :
    Stress.Insertion.Radial.vector (magneticExtension K) Δ b = (b.scale Δ)⁻¹ • outside K Δ b.label b.outer := by
  have hi : inversion ∘ b.outer = b.point := funext fun k => inv_twice (b.point k)
  have ho : outside K Δ b.label b.outer = b.scale Δ •
      Stress.Insertion.Radial.vector (magneticExtension K) Δ b := by
    rw [outside, hi, vector_eq_state]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by rw [← congrFun hi k]; rfl
  rw [ho, inv_smul_smul₀ (b.scale_pos Δ).ne']

theorem outer_scale {n : ℕ} {y : Config 2 n} (hy : y ∈ Outer n) (hs : UnitRadius s) :
    s⁻¹ • y ∈ Outer n := by
  have hi : 0 < s⁻¹ := inv_pos.mpr hs.1
  refine ⟨fun j k h => hy.1 (smul_right_injective _ hi.ne' h), fun k => ?_⟩
  rw [Pi.smul_apply, radius_smul hi.le]
  exact one_lt_mul_of_le_of_lt ((one_le_inv₀ hs.1).mpr hs.2) (hy.2 k)

/-- The radial vector of a component of the current in a limit of the
bond. It has the exact energy two and reads every exterior word. -/
theorem exists_vector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (hα : Vanishing α) (hG : IsLimit ν z α G) (i : Fin 3) :
    ∃ v : Magnetic K Δ, Mode (magneticExtension K) Δ 2 v ∧
      ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n), y ∈ Outer n →
        ⟪v, outside K Δ l y⟫ = G (n + 1) (single_label i l) (Fin.cons 0 y) := by
  have hk := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hk
  obtain ⟨v, hv, he⟩ := exists_aloft hν hS h ht hc hα hG i
  have hr (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n) (hy : y ∈ Outer n) :
      ⟪v, outside K Δ l y⟫ = G (n + 1) (single_label i l) (Fin.cons 0 y) :=
    read_all hν hS h l (F := fun y => G (n + 1) (single_label i l) (Fin.cons 0 y))
      (fun y hy => center_analytic hG i l hy) v
      (fun y hy hu => read_upward hν hS h hG i he l hy hu) y hy
  refine ⟨v, mode_of_decay hk hb
    (Stress.Fixed.Construction.Visible.Volume.finite hν hS h ht 2) hv fun b => ?_, hr⟩
  have hy := word_outer b
  have hi : Function.Injective (Fin.cons 0 b.outer : Config 2 (b.length + 1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨k, hk⟩ => outer_nonzero hy k hk, hy.1⟩
  obtain ⟨C, hC, hg⟩ := limit_growth hν hS h ht hα hG i b.label hi
  refine ⟨(b.scale Δ)⁻¹ * C, fun s hs => ?_⟩
  have hs₀ := hs.1
  have hz : (Fin.cons 0 (s⁻¹ • b.outer) : Config 2 (b.length + 1)) =
      s⁻¹ • (Fin.cons 0 b.outer : Config 2 (b.length + 1)) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change (0 : Point 2) = s⁻¹ • 0
      rw [smul_zero]
    · rfl
  have h₁ := hg ⟨s⁻¹, inv_pos.mpr hs₀⟩
  rw [← hz] at h₁
  have hp : 0 < s ^ (-Δ) := Real.rpow_pos_of_pos hs₀ _
  have hq : (s ^ (-Δ)) ^ b.length * (s⁻¹⁻¹ ^ 2 * (s⁻¹ ^ (-Δ)) ^ b.length) = s ^ (2 : ℝ) := by
    rw [inv_inv, Real.inv_rpow hs₀.le, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow,
      mul_one, Real.rpow_two]
  rw [vector_outer, map_smul, flow_outside hk hb hs b.label hy, real_inner_smul_right,
    real_inner_smul_right, hr _ _ _ (outer_scale hy hs), abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (b.scale_pos Δ)), abs_of_pos (pow_pos hp _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (b.scale_pos Δ)).le
  refine (mul_le_mul_of_nonneg_left h₁ (pow_pos hp _).le).trans_eq ?_
  rw [mul_left_comm, hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
