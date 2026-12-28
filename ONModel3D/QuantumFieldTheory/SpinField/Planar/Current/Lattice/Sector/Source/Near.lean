module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Estimate

/-!
# Tuples with two close sites

The part of a product of windows where two sites are closer than a
small multiple of the radius has a small prediction, uniformly in the
radius. The remaining tuples are separated.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Displacement.Fold (side pair scale count fee fee_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {k : ℕ}

/-- Tuples with two sites closer than δ r. -/
def near (δ : ℝ) (r : ℕ) (l : Fin k → Fin 2) : Finset (Fin k → Site) :=
  open Classical in
  (tuples (3 * r) l).filter fun x => ∃ i j, i ≠ j ∧ dist (x i) (x j) < δ * r

def apart (δ : ℝ) (r : ℕ) (l : Fin k → Fin 2) : Finset (Fin k → Site) :=
  tuples (3 * r) l \ near δ r l

theorem near_subset (δ : ℝ) (r : ℕ) (l : Fin k → Fin 2) : near δ r l ⊆ tuples (3 * r) l := by
  classical
  exact Finset.filter_subset _ _

theorem apart_separated {δ : ℝ} {r : ℕ} {l : Fin k → Fin 2} {x : Fin k → Site}
    (hx : x ∈ apart δ r l) {i j : Fin k} (hij : i ≠ j) : δ * r ≤ dist (x i) (x j) := by
  classical
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hx
  by_contra hn
  exact h₂ (Finset.mem_filter.mpr ⟨h₁, i, j, hij, lt_of_not_ge hn⟩)

/-- The normalization of the windows exceeds the unit at the radius. -/
theorem unit_scale (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    Stress.Fixed.Gap.Report.unit ν r ≤ scale ν (3 * r) := by
  refine Real.sqrt_le_sqrt ?_
  have h₁ : (r : ℝ) ≤ ((3 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ 3 * r)
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg r) h₁ 3)
    (Threshold.boxSum_mono hν (by omega)) (Threshold.boxSum_pos hν r).le (by positivity)

theorem scale_inverse (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 0 < r) :
    (scale ν (3 * r))⁻¹ ≤ (Stress.Fixed.Gap.Report.unit ν r)⁻¹ :=
  inv_anti₀ (Stress.Fixed.Gap.Report.unit_pos hν hr) (unit_scale hν r)

theorem near_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (l : Fin k → Fin 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r : ℕ in atTop,
      prediction (cloud ν (3 * r) l (near δ r l)) (6 * r) ≤ κ := by
  classical
  obtain ⟨γ, c, C, hγ, -, hc, -, hr⟩ := reverseMoment_of_twist hν ht
  have hB : 0 < 2 * fee (2 * k) 1 := mul_pos two_pos (fee_pos _ _)
  obtain ⟨ε, hε, he⟩ := prediction_small hγ hc hr hB hκ
  obtain ⟨δ, hδ, hd⟩ := Stress.Fixed.Gap.Screen.collision_bound hν hS h 6 k one_pos hε
  refine ⟨δ, hδ, ?_⟩
  have h₆ : Tendsto (fun r : ℕ => 6 * r) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  filter_upwards [h₆.eventually he, hd, eventually_gt_atTop 0] with r h₁ h₂ hr₀
  have hY := near_subset δ r l
  have hdep := cloud_depends ν hY
  rw [show 2 * (3 * r) = 6 * r by ring] at hdep
  refine h₁ _ (cloud_continuous ν hY) hdep
    (cloud_volume hν (by omega) (by omega) hY) ?_
  have hb := h₂ k le_rfl l (near δ r l) (fun _ => (scale ν (3 * r))⁻¹ ^ k)
    (fun x hx i => by
      have := tuples_box (hY hx) i
      rwa [show 2 * (3 * r) = 6 * r by ring] at this)
    (fun x _ => by
      have h₀ := inv_nonneg.mpr (Displacement.Fold.scale_nonneg ν (3 * r))
      rw [abs_of_nonneg (pow_nonneg h₀ k), one_div]
      exact pow_le_pow_left₀ h₀ (scale_inverse hν hr₀) k)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  refine le_trans (le_of_eq ?_) hb
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [sq_abs, cloud_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source
end
