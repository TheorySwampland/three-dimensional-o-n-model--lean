module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Iterate

/-! # The insertion bound on arbitrary normalized magnetic words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z₀ : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
  {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

variable {ι : Type} [Fintype ι] {z : Point 2} {t u : ℝ}

theorem centered_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ))
    (hz : radius z = 1/2) (i : Fin 2) (w : ι → Word) (c : ι → ℝ) :
    ‖combine (step hz i ∘ w) c (basis G Δ)‖ ≤ price Δ * ‖combine w c (basis G Δ)‖ :=
  symmetric_bound (price_pos Δ) (step hz i) (basis G Δ)
    (iterate_bound hν hS h hG hc hz i) (symmetric hc hz i) w c

def inserted (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (z : Point 2) (i : Fin 2)
    (a : Word) : Space G Δ :=
  energy Δ a.length (1/16) • state G Δ (Fin.cons i a.label)
    (Fin.cons z ((1/16:ℝ) • a.point))

theorem sandwich (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ))
    (hz : radius z = 1/2) (ht : 0 < t) (ht' : t ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (hs : t * shrink * u = 1/16) (i : Fin 2) (w : ι → Word) (c : ι → ℝ) :
    mass Δ (t • z) * ‖combine w c (inserted G Δ (t • z) i)‖ ≤
      price Δ * ‖combine w c (vector G Δ)‖ := by
  have hb := boundedOrbit hν hS h hG hc
  let c' := fun j => c j / weight Δ (w j)
  let x := reduce hu hu' ∘ w
  have hl := (scale_bound hc hb ht ht' (step hz i ∘ x) c').trans
    ((centered_bound hν hS h hG hc hz i x c').trans
      (mul_le_mul_of_nonneg_left (scale_bound hc hb hu hu' w c') (price_pos Δ).le))
  have he : combine w c' (basis G Δ) = combine w c (vector G Δ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [basis, ← mul_smul, show c' j * weight Δ (w j) = c j from
      div_mul_cancel₀ _ (weight_pos _ _).ne']
  have hf : combine (reduce ht ht' ∘ step hz i ∘ x) c' (basis G Δ) =
      mass Δ (t • z) • combine w c (inserted G Δ (t • z) i) := by
    rw [combine, combine, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x, Function.comp_apply, basis_insert G Δ hz i _ ht ht' hu hu' hs,
      inserted, ← mul_smul]
    have hp := (weight_pos Δ (w j)).ne'
    unfold c'
    congr 1
    field_simp
  rw [he, hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _)] at hl
  exact hl

/-- The same factor `1/16` acts on the old word throughout the
annulus. Its energy multiplier belongs to the inserted state. -/
theorem annulus_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z₀ μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ))
    (h₁ : 1/8 ≤ radius z) (h₂ : radius z ≤ 1/2)
    (i : Fin 2) (w : ι → Word) (c : ι → ℝ) :
    ‖combine w c (inserted G Δ z i)‖ ≤
      (price Δ / (1/8:ℝ)^Δ) * ‖combine w c (vector G Δ)‖ := by
  let t := 2 * radius z
  have ht : 0 < t := by unfold t; linarith
  have ht' : t ≤ 1 := by unfold t; linarith
  have hu' : shrink / t ≤ 1 := by
    rw [div_le_iff₀ ht]
    unfold t shrink
    linarith
  have hz : radius (t⁻¹ • z) = 1/2 := by
    rw [radius_smul (inv_nonneg.mpr ht.le), inv_mul_eq_div, div_eq_iff ht.ne']
    unfold t
    ring
  have hs : t * shrink * (shrink / t) = 1/16 := by
    unfold shrink
    field_simp
    norm_num
  have hl := sandwich hν hS h hG hc hz ht ht' (div_pos shrink_pos ht) hu' hs i w c
  rw [smul_inv_smul₀ ht.ne'] at hl
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/8) Δ),
    mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by norm_num) h₁ (by linarith only [h.lower] : 0 ≤ Δ))
    (norm_nonneg _)).trans hl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
