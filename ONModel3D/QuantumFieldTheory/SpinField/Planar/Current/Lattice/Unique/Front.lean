module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Smear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Step

/-!
# Small smeared readings and slabs

A function almost orthogonal to a region has small smeared readings there.
The loss is the norm of the smeared representative. The densities used
later live on slabs parallel to the reflection plane, whose volume is
proportional to their width.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {D : VectorKernel}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {T : Set (Point 2)} {κ : ℝ}
    {k k' : Fin 3 → Point 2 → ℝ} {F : Space μ} {r s : Spacing} {V : Set (Point 2)}


theorem coordinate_le (x : Point 2) (i : Fin 3) : |x i| ≤ radius x := by
  have he : radius x = ‖WithLp.toLp 2 x‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  rw [he]
  exact PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- Points far on the left are clear of a half space. -/
theorem half_clear {a : ℝ} {x : Point 2} (h : x 0 + r.val ≤ a) : x ∈ clear {y | a < y 0} r := by
  intro y hy
  have h₁ := (le_abs_self _).trans (coordinate_le (y - x) 0)
  have h₂ : a < y 0 := hy
  rw [Pi.sub_apply] at h₁
  change r.val < radius (y - x)
  linarith only [h, h₁, h₂]

theorem half_open (a : ℝ) : IsOpen {y : Point 2 | a < y 0} :=
  isOpen_lt continuous_const (continuous_apply 0)

theorem smeared_add (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Neutral K Δ D v) (hV : IsOpen V)
    (hF : F ∈ regionSpace hm V) {T' : Set (Point 2)} {κ' : ℝ} (hk : Density T κ k)
    (hk' : Density T' κ' k') (hT : T ⊆ clear V r) (hT' : T' ⊆ clear V r) (a b : ℝ) :
    smeared K hm Δ v r (fun i x => a * k i x + b * k' i x) F =
      a * smeared K hm Δ v r k F + b * smeared K hm Δ v r k' F := by
  have hc (i) := value_continuous (r := r) hν hS h hm hD i hV hF
  simp only [smeared, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hk.integrable i ((hc i).mono hT)).const_mul a)
      ((hk'.integrable i ((hc i).mono hT')).const_mul b)]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

theorem smeared_sub (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Neutral K Δ D v) (hV : IsOpen V)
    {G : Space μ} (hF : F ∈ regionSpace hm V) (hG : G ∈ regionSpace hm V) (hk : Density T κ k)
    (hT : T ⊆ clear V r) : smeared K hm Δ v r k (F - G) =
      smeared K hm Δ v r k F - smeared K hm Δ v r k G := by
  have hc {P : Space μ} (hP : P ∈ regionSpace hm V) (i) := value_continuous (r := r) hν hS h hm hD i hV hP
  rw [smeared, smeared, smeared, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_sub (hk.integrable i ((hc hF i).mono hT)) (hk.integrable i ((hc hG i).mono hT))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ T
  · rw [value_sub hm (v i) (mem_outer hm Δ hF (hT hx)) (mem_outer hm Δ hG (hT hx)), mul_sub]
  · rw [hk.support i x hx, zero_mul, zero_mul, zero_mul, sub_zero]

/-- The smeared reading does not depend on the radius. -/
theorem smeared_radius (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Neutral K Δ D v) (hV : IsOpen V)
    (hF : F ∈ regionSpace hm V) (hk : Density T κ k) (hr : T ⊆ clear V r) (hs : T ⊆ clear V s) :
    smeared K hm Δ v r k F = smeared K hm Δ v s k F := by
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ T
  · rw [value_radius hν hS h hm hD i hV hF (hr hx) (hs hx)]
  · rw [hk.support i x hx, zero_mul, zero_mul]

/-- The direct bound of a smeared reading at a fixed distance. -/
theorem smeared_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hk : Density T κ k) :
    |smeared K hm Δ v r k F| ≤ κ * volume.real T * ((r.val ^ 2)⁻¹ * ((∑ i, ‖v i‖) * ‖F‖)) := by
  have hone (i : Fin 3) : |∫ x, k i x * value K hm Δ (v i) r F x| ≤
      κ * ((r.val ^ 2)⁻¹ * (‖v i‖ * ‖F‖)) * volume.real T := by
    rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun x hx => by
      rw [hk.support i x hx, zero_mul]]
    refine norm_setIntegral_le_of_norm_le_const (hk.compact.measure_lt_top (μ := volume)) fun x _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hk.bound i x) (value_bound hν hS h hm (v i) r F x) (norm_nonneg _) hk.nonneg
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hone i).trans_eq ?_)
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Near orthogonality to the collar makes a smeared reading small. -/
theorem exists_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hD : Neutral K Δ D v)
    (B : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (r : Spacing), r.val ≤ 1 → ∀ (T : Set (Point 2)) (κ : ℝ)
      (k : Fin 3 → Point 2 → ℝ), T ⊆ Metric.closedBall 0 B → Density T κ k →
      ∀ V : Set (Point 2), IsOpen V → T ⊆ clear V r → ∀ F ∈ regionSpace hm V, ∀ η : ℝ, 0 ≤ η →
      (∀ Z ∈ regionSpace hm (collar T r.val), |⟪Z,F⟫| ≤ η * (1 + ‖Z‖)) →
      |smeared K hm Δ v r k F| ≤ η * (1 + C * κ * r.val ^ (-(4 / 5) : ℝ) * √(volume.real T)) +
        C * κ * r.val ^ 2 * volume.real T * ‖F‖ := by
  obtain ⟨C, hC, A, hA⟩ := exists_sampler (p := 402) hν hS h ht hm hD.energy (by norm_num)
  obtain ⟨C', hC', hsm⟩ := exists_smear hA hν hS h hD hC.le B
  refine ⟨C', hC', fun r hr T κ k hTB hk V hV hT F hF η hη hZ => ?_⟩
  obtain ⟨Z, hZm, hZn, hZr⟩ := hsm r hr T κ k hTB hk
  have h₁ := abs_sub_abs_le_abs_sub (smeared K hm Δ v r k F) ⟪Z,F⟫
  have h₂ := (hZ Z hZm).trans (mul_le_mul_of_nonneg_left (add_le_add_right hZn 1) hη)
  linarith only [h₁, h₂, hZr V hV hT F hF]

/-- The part of a ball in a slab around the plane. -/
@[expose] def slab (B w : ℝ) : Set (Point 2) := {x | ‖x‖ ≤ B ∧ |x 0| ≤ w}

theorem slab_volume {B w : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) {T : Set (Point 2)} (hT : T ⊆ slab B w) :
    volume.real T ≤ 8 * B ^ 2 * w := by
  let b : Point 2 := ![w, B, B]
  have hb : -b ≤ b := by
    intro i
    fin_cases i <;> simp [b, hw, hB]
  have hsub : T ⊆ Set.Icc (-b) b := by
    intro x hx
    have h₀ := (hT hx).2
    have h₁ := (norm_le_pi_norm x 1).trans (hT hx).1
    have h₂ := (norm_le_pi_norm x 2).trans (hT hx).1
    rw [Real.norm_eq_abs, abs_le] at h₁ h₂
    rw [abs_le] at h₀
    constructor <;> intro i <;> fin_cases i <;> simp [b, h₀, h₁, h₂]
  refine (measureReal_mono hsub (isCompact_Icc.measure_ne_top)).trans_eq ?_
  rw [measureReal_def, Real.volume_Icc_pi_toReal hb]
  change ∏ i : Fin 3, (b i - -b i) = _
  rw [Fin.prod_univ_three]
  change (w - -w) * (B - -B) * (B - -B) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
