module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialCluster
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import MaximalCorrelation.Bound

/-! Support radii for coarse pin readings measured on the underlying spin lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
namespace Cluster

open Critical OrderedPhase Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {n s q : ℕ} {L : ℝ} {u : Point 2} {b : Spacing} {d : Site}

/-- A finite collection of scalar pin readings evaluated on the spin lattice. -/
def values (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ)
    (f : Fin n → SpinTest 1) (σ : SpinConfiguration 2) : Fin n → ℝ :=
  fun i => reading ν s q (projectTest 0 (f i)) σ

theorem continuous_values (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ)
    (f : Fin n → SpinTest 1) : Continuous (values ν s q f) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ => continuous_const.mul
    ((continuous_pin ν s (center s j) (block s j) 1).sub continuous_const)

private theorem physical_center (hs : 1 ≤ s) (hq : 1 ≤ q)
    (hscale : b.val = (64 * (s : ℝ) * q)⁻¹) (i : Site) :
    latticePoint b.val (center s i) = point q i := by
  have hs' : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext j
  simp only [latticePoint, center, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, point, hscale]
  field_simp
  norm_num

private theorem near_outer (hs : 1 ≤ s) (hq : 1 ≤ q)
    (hscale : b.val = (64 * (s : ℝ) * q)⁻¹) (hb : b.val ≤ 1)
    (hd : ‖latticePoint b.val d - u‖ ≤ b.val)
    {i : Site} (hi : ‖point q i - u‖ ≤ L) :
    (outer s (center s i) : Set Site) ⊆ Metric.closedBall d (readingRadius b (L + 1)) := by
  intro x hx
  have hx' := mem_box_norm.mp (mem_move_iff.mp hx)
  have ht : dist (latticePoint b.val x) (point q i) ≤ 1 := by
    rw [← physical_center hs hq hscale, dist_sample_site, dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left hx' b.property.le).trans ?_
    have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
    have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [hscale, inv_mul_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  apply site_near_center hb hd
  rw [← dist_eq_norm]
  exact (dist_triangle _ (point q i) u).trans
    ((add_le_add ht (show dist (point q i) u ≤ L by rwa [dist_eq_norm])).trans_eq (add_comm _ _))

theorem local_values (hs : 1 ≤ s) (hq : 1 ≤ q)
    (hscale : b.val = (64 * (s : ℝ) * q)⁻¹) (hb : b.val ≤ 1)
    (hd : ‖latticePoint b.val d - u‖ ≤ b.val)
    {f : Fin n → SpinTest 1} (hf : ∀ i y, f i y ≠ 0 → ‖y - u‖ ≤ L)
    {F : (Fin n → ℝ) → ℝ} (hF : Continuous F) :
    IsLocalL2 ν.toMeasure (Metric.closedBall d (readingRadius b (L + 1)))
      (fun σ => F (values ν s q f σ)) := by
  have hc := hF.comp (continuous_values ν s q f)
  refine ⟨hc.measurable, hc.memLp_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  intro σ τ he
  apply congrArg F
  funext i
  apply Finset.sum_congr rfl
  intro j _
  by_cases hf' : f i (point q j) = 0
  · simp only [weight, projectTest_apply, hf', PiLp.zero_apply, mul_zero, zero_mul]
  · have hh : H ν s j σ = H ν s j τ :=
      pin_depends ν s (center s j) (block s j) 1
        (fun x hx => he x (near_outer hs hq hscale hb hd (hf i _ hf') hx))
    rw [hh]

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState maximal_correlation_bound_explicit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

/-- A lattice bound for arbitrary continuous functions of two finite windows.
The factor in front depends only on their physical sizes and separation. -/
theorem covariance_bound {m : ℕ} (hν : IsReflectionPositiveState ν.toMeasure)
    (hs : 1 ≤ s) (hq : 1 ≤ q) (f : Fin n → SpinTest 1) (g : Fin m → SpinTest 1)
    (hL : 0 ≤ L) (hf : ∀ i y, f i y ≠ 0 → ‖y‖ ≤ L)
    (hg : ∀ i y, g i y ≠ 0 → ‖y‖ ≤ L) (hu : 8 * (L + 1 + 3) ≤ ‖u‖)
    {F : (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    let X := fun σ => F (values ν s q f σ)
    let Y := fun σ => G (values ν s q (fun j => spatialShift (-u) (g j)) σ)
    |(∫ σ, X σ * Y σ ∂ν.toMeasure) -
      (∫ σ, X σ ∂ν.toMeasure) * ∫ σ, Y σ ∂ν.toMeasure| ≤
      600 * (L + 1 + 3) / ‖u‖ *
        Real.sqrt ((∫ σ, X σ ^ 2 ∂ν.toMeasure) * ∫ σ, Y σ ^ 2 ∂ν.toMeasure) := by
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  let b : Spacing := ⟨(64 * (s : ℝ) * q)⁻¹, inv_pos.mpr (by positivity)⟩
  have hb : b.val ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  let d := translationSite b.val u
  let k := readingRadius b (L + 1)
  have hd : ‖latticePoint b.val d - u‖ ≤ b.val :=
    norm_latticePoint_translationSite_sub_le b.property u
  have hz : ‖latticePoint b.val 0 - (0 : Point 2)‖ ≤ b.val := by
    rw [sub_zero, norm_sample_site, norm_zero, mul_zero]
    exact b.property.le
  have hx := local_values (ν := ν) (f := f) hs hq rfl hb hz
    (L := L) (fun i y h => by rw [sub_zero]; exact hf i y h) hF
  have hy := local_values (ν := ν) (f := fun j => spatialShift (-u) (g j))
    hs hq rfl hb hd (L := L) (by
      intro j y h
      rw [spatialShift_apply, ← sub_eq_add_neg] at h
      exact hg j _ h) hG
  obtain ⟨hsep, hbound⟩ := reading_separation hb (show 0 ≤ L + 1 by positivity) hd hu
  have h := maximal_correlation_bound_explicit (Spin 2) ν.toMeasure hν 0 d k k
    (by simpa only [max_self] using hsep) _ _ hx hy
  rw [covariance_eq_sub hx.memLp hy.memLp,
    Real.sqrt_mul_self (by positivity : 0 ≤ 1 + (k : ℝ))] at h
  refine h.trans (mul_le_mul hbound (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity))
  exact mul_le_mul (variance_le_expectation_sq hx.memLp.aestronglyMeasurable)
    (variance_le_expectation_sq hy.memLp.aestronglyMeasurable)
    (variance_nonneg _ _) (integral_nonneg fun _ => sq_nonneg _)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
