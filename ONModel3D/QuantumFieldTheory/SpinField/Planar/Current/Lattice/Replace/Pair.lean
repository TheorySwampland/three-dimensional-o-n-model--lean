module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bond

/-!
# A symmetric pair in place of one bond

Two spins at opposite distance q from the origin carry the internal
determinant. The strength is fixed by the magnetic constant B and by
the two-point function at the length of the pair. No measurement of two
currents enters. The difference to the bond is the error to be removed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology
open Scaling.Thermal.Dose (arm)
open StatisticalMechanics (move neighborhood)
open Stress.Fixed.Shell (Arm.two Arm.center Arm.move_subset Arm.disjoint)
open Stress.Fixed.Construction.SmallWindow

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}

/-- The site at distance q in the direction of a bond. -/
def along (i : Fin 3) (q : ℕ) : Site := Pi.single i (q : ℤ)

/-- The determinant of the spins at the negative and the positive end. -/
def det (x : Site) : Observable :=
  (fun σ : SpinConfiguration 2 => (σ (-x)).val 0 * (σ x).val 1) -
    fun σ : SpinConfiguration 2 => (σ (-x)).val 1 * (σ x).val 0

/-- The strength fixed by the four spins, in lattice units. -/
def strength (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3) (q : ℕ) : ℝ :=
  (4 * Real.pi * B)⁻¹ / ((2 * q : ℝ) ^ 2 * twoPoint ν (along i (2 * q)))

/-- The pair which takes the place of the bond. -/
def split (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3) (q : ℕ) :
    Observable := strength ν B i q • det (along i q)

/-- The bond minus the pair. -/
def error (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3) (q : ℕ) :
    Observable := atom i - split ν B i q

theorem along_mem (i : Fin 3) (q : ℕ) : along i q ∈ box q := by
  refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
  rcases eq_or_ne j i with rfl | h
  · rw [along, Pi.single_eq_same]
    omega
  · rw [along, Pi.single_eq_of_ne h]
    omega

theorem neg_along_mem (i : Fin 3) (q : ℕ) : -along i q ∈ box q :=
  mem_box_norm.mpr (by rw [norm_neg]; exact mem_box_norm.mp (along_mem i q))

theorem det_bounded (x : Site) : IsBoundedObservable (det x) :=
  ((coordinate_bounded (-x) 0).mul (coordinate_bounded x 1)).sub
    ((coordinate_bounded (-x) 1).mul (coordinate_bounded x 0))

theorem split_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3)
    (q : ℕ) : IsBoundedObservable (split ν B i q) := (det_bounded _).smul _

theorem error_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3)
    (q : ℕ) : IsBoundedObservable (error ν B i q) :=
  (atom_local i).bounded.sub (split_bounded ν B i q)

theorem split_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3)
    (q : ℕ) : DependsOn (split ν B i q) (box q : Set Site) := by
  intro σ τ h
  have h₁ := h _ (neg_along_mem i q)
  have h₂ := h _ (along_mem i q)
  simp only [split, det, Pi.smul_apply, Pi.sub_apply, h₁, h₂]

theorem error_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) (i : Fin 3)
    (hq : 1 ≤ q) : DependsOn (error ν B i q) (box q : Set Site) := by
  intro σ τ h
  have h₁ := (atom_local i).depends fun x hx => h x (Cut.box_subset hq hx)
  simp only [error, Pi.sub_apply, h₁, split_local ν B i q h]

theorem radius_along (i : Fin 3) (q : ℕ) : radius (displacement (along i q)) = q := by
  rw [radius, Finset.sum_eq_single i (fun j _ h => by simp [displacement, along, h])
    (fun h => (h (Finset.mem_univ i)).elim)]
  simp [displacement, along, Real.sqrt_sq]

theorem reach_along (i : Fin 3) (q : ℕ) : reach (along i q) = q := by
  rw [reach, radius_along, Nat.ceil_natCast]

/-- One arm at each end bounds the prediction of the determinant. -/
theorem det_prediction (hq : 0 < q) (hk : 2 * q ≤ k) (i : Fin 3) :
    prediction (det (along i q)) k ≤ 2 * arm betaChi (box (q - 1)) 0 ^ 2 := by
  let x := along i q
  have hm : q + (q - 1) ≤ k - 1 := by omega
  have hp (c d : Fin 2) : prediction (fun σ => (σ (-x)).val c * (σ x).val d) k ≤
      arm betaChi (box (q - 1)) 0 ^ 2 := by
    have hb := (coordinate_bounded (-x) c).mul (coordinate_bounded x d)
    rw [prediction_wall hb.1]
    have hi := (hb.gibbsAverage (box (k - 1))).integrable (freeCube k)
    have hs (σ : SpinConfiguration 2) :
        |gibbsAverage (box (k - 1)) (fun τ => (τ (-x)).val c * (τ x).val d) σ| ≤
          arm betaChi (box (q - 1)) 0 ^ 2 := by
      have hh := Arm.two (Arm.move_subset (along_mem i q) hm)
        (Arm.move_subset (neg_along_mem i q) hm) (Arm.disjoint hq (i := i) (by simp [along]))
        (Arm.center _ _) (Arm.center _ _) d c σ
      simp only [mul_comm (((_ : SpinConfiguration 2) (-x)).val c)]
      simpa only [Scaling.Thermal.Dose.arm_translate, sq] using hh
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi.abs (integrable_const _) hs
  have h := prediction_add_le ((coordinate_bounded (-x) 0).mul (coordinate_bounded x 1))
    (((coordinate_bounded (-x) 1).mul (coordinate_bounded x 0)).smul (-1)) k
  rw [prediction_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  refine h.trans ?_
  rw [two_mul]
  exact add_le_add (hp 0 1) (hp 1 0)

/-- The first bound, uniform in all radii beyond twice the half-width. -/
theorem split_start (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ q : ℕ in atTop, ∀ (i : Fin 3) (k : ℕ), 2 * q ≤ k →
      (q : ℝ) ^ 2 * prediction (split ν B i q) k ≤ A := by
  obtain ⟨D, hD, hc⟩ := WallGate.cost_inner ht
  obtain ⟨L, hL, hl⟩ := arm_scale_bound hν hS h hD (eventually_atTop.2 ⟨2, hc⟩) (p := 2)
    (by linarith only [h.upper]) (by norm_num)
  have h2 : Tendsto (fun q : ℕ => 2 * q) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_left q two_pos) tendsto_id
  refine ⟨|(4 * Real.pi * B)⁻¹| * (2 * L) + 1, by positivity, ?_⟩
  filter_upwards [h2.eventually (PointSplitting.unit_lower hν hS h),
    ((Ratio.tendsto_atBot_of_vanishing mesh_vanishing).comp h2).eventually hl,
    eventually_ge_atTop 1] with q hu hs hq i k hk
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hv : (mesh (2 * q)).val * (q : ℝ) = 1 / 2 := by
    rw [mesh_val (by omega : 0 < 2 * q)]
    push_cast
    field_simp
  have he := hs q (by rw [max_eq_left hq]; exact hv.le.trans (by norm_num))
  rw [max_eq_left hq, armCost, ite_eq_right (by omega : q ≠ 0)] at he
  simp only [Function.comp_apply, hv] at he
  have he' : (z (mesh (2 * q))).val ^ 2 * arm betaChi (box (q - 1)) 0 ^ 2 ≤ L * 4 := by
    refine he.trans_eq ?_
    norm_num [Real.rpow_neg]
  have hg := Threshold.twoPoint_pos hν (along i (2 * q))
  have hz := hu (along i (2 * q)) (reach_along i (2 * q))
  have hsq : (0 : ℝ) < (2 * q : ℝ) ^ 2 := by positivity
  have hst : (q : ℝ) ^ 2 * |strength ν B i q| ≤
      |(4 * Real.pi * B)⁻¹| / 4 * (z (mesh (2 * q))).val ^ 2 := by
    rw [strength, abs_div, abs_of_pos (mul_pos hsq hg), mul_div_assoc', div_le_iff₀ (by positivity)]
    calc
      _ = |(4 * Real.pi * B)⁻¹| * (q : ℝ) ^ 2 * 1 := by ring
      _ ≤ |(4 * Real.pi * B)⁻¹| * (q : ℝ) ^ 2 *
          ((z (mesh (2 * q))).val ^ 2 * twoPoint ν (along i (2 * q))) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  rw [split, prediction_smul, ← mul_assoc]
  calc
    _ ≤ (|(4 * Real.pi * B)⁻¹| / 4 * (z (mesh (2 * q))).val ^ 2) *
        (2 * arm betaChi (box (q - 1)) 0 ^ 2) :=
      mul_le_mul hst (det_prediction hq hk i) (prediction_nonneg _ _) (by positivity)
    _ = |(4 * Real.pi * B)⁻¹| / 2 *
        ((z (mesh (2 * q))).val ^ 2 * arm betaChi (box (q - 1)) 0 ^ 2) := by ring
    _ ≤ |(4 * Real.pi * B)⁻¹| / 2 * (L * 4) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ ≤ _ := by linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
