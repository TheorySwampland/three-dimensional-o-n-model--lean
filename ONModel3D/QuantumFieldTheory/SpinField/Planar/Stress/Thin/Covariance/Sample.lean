module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialShift
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Discrete

/-! # Pair sampling of pinned blocks

At each fixed physical window the cutoff at lattice radius q² disappears
eventually. Changing variables to the displacement then uses stationarity
at exactly the chosen block spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def meshScale (q : ℕ) : Scale := ⟨max 1 (q : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩

theorem meshScale_val {q : ℕ} (hq : 1 ≤ q) : (meshScale q).val = (q : ℝ) :=
  max_eq_right (by exact_mod_cast hq)

theorem meshScale_grows {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => meshScale (q n)) atTop atTop := by
  apply tendsto_Ioi_atTop.mpr
  exact (tendsto_natCast_atTop_atTop.comp hq).congr' <|
    (hq.eventually (eventually_ge_atTop 1)).mono fun _ h => (meshScale_val h).symm

theorem outside_cutoff (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∀ᶠ q : ℕ in atTop, ∀ x ∉ box (q ^ 2), f (Law.point q x) = 0 := by
  obtain ⟨r, hr⟩ := hf.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop r)] with q hq hqr x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have hb := (hr _ hm).trans hqr
  have he : Law.point q x = samplePoint (meshScale q) x := by
    funext i
    change (x i : ℝ) / q = (x i : ℝ) / (meshScale q).val
    rw [meshScale_val hq]
  have hn : ‖samplePoint (meshScale q) x‖ = (meshScale q).val⁻¹ * ‖x‖ := by
    rw [samplePoint_eq_latticePoint]
    exact norm_sample_site (Spectral.spacing (meshScale q)) x
  rw [he, hn] at hb
  rw [meshScale_val hq, inv_mul_le_iff₀ (by positivity)] at hb
  exact hx (mem_box_norm.mpr (by simpa [pow_two] using hb))

theorem finite_pair (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (V : Finset Site)
    (a b : Site → ℝ) :
    (∫ σ, Laplace.read (H ν s) V a σ * Laplace.read (H ν s) V b σ ∂ν.toMeasure) =
      ∑ x ∈ V, ∑ y ∈ V, a x * b y * D ν s (y-x) := by
  have hc (x : Site) : Continuous fun σ => H ν s x σ - 1 :=
    (continuous_pin _ _ _ _ _).sub continuous_const
  have hi (x y : Site) : Integrable (fun σ =>
      a x * b y * ((H ν s x σ - 1) * (H ν s y σ - 1))) ν.toMeasure :=
    (((hc x).mul (hc y)).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have he (σ : SpinConfiguration 2) :
      Laplace.read (H ν s) V a σ * Laplace.read (H ν s) V b σ =
        ∑ x ∈ V, ∑ y ∈ V, a x * b y * ((H ν s x σ - 1) * (H ν s y σ - 1)) := by
    unfold Laplace.read
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [integral_const_mul, D_sub hν]

/-- Exact normalization of the product of two row observations.
The threshold depends on the test supports and is independent of s. -/
theorem discrete (hν : IsFreeBoundaryState betaChi ν)
    (f g : RealTest) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ∀ᶠ q : ℕ in atTop, ∀ s : ℕ,
      (∫ σ, Law.reading ν s q f σ * Law.reading ν s q g σ ∂ν.toMeasure) =
        (meshScale q).val⁻¹ ^ 5 * ∑' z : Site, ∑' x : Site,
          f (samplePoint (meshScale q) x) *
          g (samplePoint (meshScale q) x + samplePoint (meshScale q) z) * D ν s z := by
  filter_upwards [outside_cutoff f hf, outside_cutoff g hg, eventually_ge_atTop 1]
    with q h₁ h₂ hq s
  let V := box (q ^ 2)
  let F (x y : Site) := f (Law.point q x) * g (Law.point q y) * D ν s (y - x)
  have hz (x y : Site) (h : (x, y) ∉ V ×ˢ V) : F x y = 0 := by
    unfold F
    by_cases hx : x ∈ V
    · have hy : y ∉ V := fun hy => h (Finset.mem_product.mpr ⟨hx, hy⟩)
      rw [h₂ y hy, mul_zero, zero_mul]
    · rw [h₁ x hx, zero_mul, zero_mul]
  have hc (x y : Site) : Law.weight q f x * Law.weight q g y =
      (meshScale q).val⁻¹ ^ 5 * (f (Law.point q x) * g (Law.point q y)) := by
    rw [Law.weight, Law.weight, meshScale_val hq, mul_mul_mul_comm, ← sq,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg q : 0 ≤ (q : ℝ)),
      show -(5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg q), Real.rpow_natCast, inv_pow]
  have he : Law.point q = samplePoint (meshScale q) := by
    funext x i
    change (x i : ℝ) / q = (x i : ℝ) / (meshScale q).val
    rw [meshScale_val hq]
  rw [Law.reading, Law.reading, finite_pair hν]
  calc
    _ = (meshScale q).val⁻¹ ^ 5 * ∑ x ∈ V, ∑ y ∈ V, F x y := by
      simp only [V, F, hc, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [sum_displacement V V F hz]; simp only [F, he, samplePoint_add, add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
