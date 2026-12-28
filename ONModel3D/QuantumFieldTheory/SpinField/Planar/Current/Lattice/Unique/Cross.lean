module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Sample

/-!
# Decay of the pairing of two samples

For distant centers replace first one sample and then the other by a
sample of half the distance. Each replacement costs the reading error only.
The last pairing is bounded by the two norms at the large radius. All
centers together obey one bound with an integrable singularity.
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
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {p C : ℝ}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {A : Fin 3 → Spacing → Spacing → Point 2 → Space μ}


theorem disk_open (x : Point 2) (r : ℝ) : IsOpen (disk x r) := by
  have hc : Continuous fun y : Point 2 => Critical.Interaction.radius (y - x) :=
    Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const)
  exact isOpen_lt hc continuous_const

theorem radius_triangle (x y u : Point 2) :
    radius (x - y) ≤ radius (u - x) + radius (u - y) := by
  have he (w : Point 2) : radius w = ‖WithLp.toLp 2 w‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  rw [he, he, he, show x - y = (u - y) - (u - x) by abel, WithLp.toLp_sub]
  exact (norm_sub_le _ _).trans_eq (add_comm _ _)

/-- A ball is clear of another center as soon as the distance exceeds both radii. -/
theorem disk_clear {x y : Point 2} {r s : Spacing} (h : r.val + s.val ≤ radius (x - y)) :
    x ∈ clear (disk y r.val) s := by
  intro u hu
  have h₁ := radius_triangle x y u
  have h₂ : radius (u - y) < r.val := hu
  change s.val < radius (u - x)
  linarith only [h, h₁, h₂]

/-- The pairing of two distant samples. -/
theorem Sampler.far (hA : Sampler K hm Δ v p C A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) {D : VectorKernel}
    (hD : Neutral K Δ D v) (hC : 0 ≤ C) {V : ℝ} (hV : ∀ i, ‖v i‖ ≤ V) (i j : Fin 3)
    {r t : Spacing} (ht : t.val ≤ 1) {x y : Point 2} (hxy : 2 * r.val ≤ radius (x - y)) :
    |⟪A i r t x,A j r t y⟫| ≤ C * (t.val ^ 2)⁻¹ * (16 * V * (radius (x - y) ^ 4)⁻¹ +
      3 * C * t.val ^ (p - 2) * (r.val ^ 4)⁻¹) := by
  have hr : 0 < r.val := r.property
  have ht₀ : 0 < t.val := t.property
  let R : Spacing := ⟨radius (x - y) / 2, by change 0 < radius (x - y) / 2; linarith only [hr, hxy]⟩
  have hR : 0 < R.val := R.property
  have hrR : r.val ≤ R.val := by change r.val ≤ radius (x - y) / 2; linarith only [hxy]
  have hℓ : radius (x - y) = 2 * R.val := by change _ = 2 * (radius (x - y) / 2); ring
  have hyx : radius (y - x) = radius (x - y) := by
    rw [← neg_sub x y, Stress.Geometry.radius_neg]
  let F := A j r t y
  let G := A i R t x
  have hF : F ∈ regionSpace hm (disk y r.val) := hA.local' j r t ht y
  have hG : G ∈ regionSpace hm (disk x R.val) := hA.local' i R t ht x
  have hxr : x ∈ clear (disk y r.val) r := disk_clear (by rw [hℓ]; linarith only [hrR])
  have hxR : x ∈ clear (disk y r.val) R := disk_clear (by rw [hℓ]; linarith only [hrR])
  have hyr : y ∈ clear (disk x R.val) r := disk_clear (by rw [hyx, hℓ]; linarith only [hrR])
  have hyR : y ∈ clear (disk x R.val) R := disk_clear (by rw [hyx, hℓ]; linarith only)
  have hFn : ‖F‖ ≤ C * (t.val ^ 2 * r.val ^ 2)⁻¹ := hA.bound j r t ht y
  have hGn : ‖G‖ ≤ C * (t.val ^ 2 * R.val ^ 2)⁻¹ := hA.bound i R t ht x
  have h₁ := hA.reads i r t ht x F (mem_outer hm Δ hF hxr)
  have h₂ := hA.reads i R t ht x F (mem_outer hm Δ hF hxR)
  have h₃ := hA.reads j r t ht y G (mem_outer hm Δ hG hyr)
  rw [value_radius hν hS h hm hD i (disk_open _ _) hF hxr hxR] at h₁
  rw [value_radius hν hS h hm hD j (disk_open _ _) hG hyr hyR] at h₃
  have h₄ := value_bound hν hS h hm (v j) R G y
  have hsym : ⟪F,G⟫ = ⟪G,F⟫ := real_inner_comm _ _
  rw [hsym] at h₃
  let τ := t.val ^ (p - 2)
  have hτ : 0 ≤ τ := Real.rpow_nonneg ht₀.le _
  have hV₀ : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  have hRr : (R.val ^ 2)⁻¹ ≤ (r.val ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hrR 2)
  have e₁ : C * (r.val ^ 2)⁻¹ * τ * ‖F‖ ≤ C * (t.val ^ 2)⁻¹ * (C * τ * (r.val ^ 4)⁻¹) := by
    refine (mul_le_mul_of_nonneg_left hFn (by positivity)).trans_eq ?_
    rw [mul_inv, show (r.val ^ 4)⁻¹ = (r.val ^ 2)⁻¹ * (r.val ^ 2)⁻¹ by
      rw [← mul_inv, ← pow_add]]
    ring
  have e₂ : C * (R.val ^ 2)⁻¹ * τ * ‖F‖ ≤ C * (t.val ^ 2)⁻¹ * (C * τ * (r.val ^ 4)⁻¹) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRr hC) hτ) (norm_nonneg _)).trans e₁
  have hGn' : ‖G‖ ≤ C * (t.val ^ 2 * r.val ^ 2)⁻¹ := by
    refine hGn.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left hRr (by positivity)
  have e₃ : C * (r.val ^ 2)⁻¹ * τ * ‖G‖ ≤ C * (t.val ^ 2)⁻¹ * (C * τ * (r.val ^ 4)⁻¹) := by
    refine (mul_le_mul_of_nonneg_left hGn' (by positivity)).trans_eq ?_
    rw [mul_inv, show (r.val ^ 4)⁻¹ = (r.val ^ 2)⁻¹ * (r.val ^ 2)⁻¹ by
      rw [← mul_inv, ← pow_add]]
    ring
  have e₄ : (R.val ^ 2)⁻¹ * (‖v j‖ * ‖G‖) ≤ C * (t.val ^ 2)⁻¹ * (16 * V * (radius (x - y) ^ 4)⁻¹) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hV j) hGn (norm_nonneg _) hV₀)
      (by positivity)).trans_eq ?_
    rw [hℓ, mul_pow, mul_inv, mul_inv, show (R.val ^ 4)⁻¹ = (R.val ^ 2)⁻¹ * (R.val ^ 2)⁻¹ by
      rw [← mul_inv, ← pow_add]]
    ring
  have hsum : |⟪A i r t x,F⟫| ≤ C * (r.val ^ 2)⁻¹ * τ * ‖F‖ + C * (R.val ^ 2)⁻¹ * τ * ‖F‖ +
      C * (r.val ^ 2)⁻¹ * τ * ‖G‖ + (R.val ^ 2)⁻¹ * (‖v j‖ * ‖G‖) := by
    rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]
  refine (hsum.trans (add_le_add (add_le_add (add_le_add e₁ e₂) e₃) e₄)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
