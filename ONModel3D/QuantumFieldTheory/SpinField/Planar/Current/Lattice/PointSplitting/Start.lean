module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# The first bound for a spin pair

Each end is resampled in a small box around it. The two boxes are
disjoint, so the prediction of the determinant costs one arm for each
end. In the unit of the pair this gives the inverse square of its length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Scaling.Thermal.Dose (arm)
open StatisticalMechanics (move neighborhood)
open Stress.Fixed.Construction.SmallWindow
open Stress.Fixed.Shell (Arm.two Arm.center Arm.move_subset)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C B : ℝ} {G : Mixed}

theorem radius_le_norm (ξ : Site) : radius (displacement ξ) ≤ 2 * ‖ξ‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h (i : Fin 3) : displacement ξ i ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hi := norm_le_pi_norm ξ i
    rwa [Int.norm_eq_abs] at hi
  calc
    _ ≤ ∑ _i : Fin 3, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ ≤ (2 * ‖ξ‖) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith only [sq_nonneg ‖ξ‖]

/-- The two boxes have disjoint neighborhoods. -/
theorem boxes_disjoint {ξ : Site} {r : ℕ} (hr : 0 < r) (h : 8 * r ≤ reach ξ)
    (h' : 4 ≤ reach ξ) :
    Disjoint (neighborhood (move 0 (box (r - 1)))) (move ξ (box (r - 1))) := by
  refine Finset.disjoint_left.mpr fun y hy hx => ?_
  have hn := StatisticalMechanics.PhaseDiagram.XY.Current.Packing.neighborhood_move_subset 0 _ hy
  obtain ⟨a, ha, ha'⟩ := Finset.mem_map.mp hn
  obtain ⟨b, hb, hb'⟩ := Finset.mem_map.mp hx
  change 0 + a = y at ha'
  change ξ + b = y at hb'
  have hm : a ∈ box r := Cut.box_subset (by omega) (Activation.neighborhood_box _ ha)
  have he : ξ = a - b := by rw [← ha', zero_add] at hb'; exact eq_sub_of_add_eq hb'
  have h₁ := mem_box_norm.mp hm
  have h₂ := mem_box_norm.mp (Cut.box_subset (Nat.sub_le r 1) hb)
  have h₃ : ‖ξ‖ ≤ 2 * (r : ℝ) := by
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])
  have h₄ := radius_le_norm ξ
  have h₅ := reach_lt ξ
  have h₆ : 8 * (r : ℝ) ≤ reach ξ := by exact_mod_cast h
  have h₇ : (4 : ℝ) ≤ reach ξ := by exact_mod_cast h'
  linarith only [h₃, h₄, h₅, h₆, h₇]

theorem product_prediction {ξ : Site} {r k : ℕ} (hr : 0 < r) (h : 8 * r ≤ reach ξ)
    (h' : 4 ≤ reach ξ) (hk : 2 * reach ξ ≤ k) (i j : Fin 2) :
    prediction (fun σ => (σ 0).val i * (σ ξ).val j) k ≤ arm betaChi (box (r - 1)) 0 ^ 2 := by
  have hb := (coordinate_bounded 0 i).mul (coordinate_bounded ξ j)
  rw [prediction_wall hb.1]
  have hi := (hb.gibbsAverage (box (k - 1))).integrable (freeCube k)
  have hp (σ : SpinConfiguration 2) :
      |gibbsAverage (box (k - 1)) (fun τ => (τ 0).val i * (τ ξ).val j) σ| ≤
        arm betaChi (box (r - 1)) 0 ^ 2 := by
    have hs := Arm.two (Arm.move_subset (zero_mem_box 0) (by omega : 0 + (r - 1) ≤ k - 1))
      (Arm.move_subset (mem_reach ξ) (by omega : reach ξ + (r - 1) ≤ k - 1))
      (boxes_disjoint hr h h') (Arm.center _ _) (Arm.center _ _) i j σ
    simpa only [Scaling.Thermal.Dose.arm_translate, sq] using hs
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const _) hp

theorem prediction_sub_le {X Y : Observable} (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (n : ℕ) :
    prediction (X - Y) n ≤ prediction X n + prediction Y n := by
  have h := prediction_add_le hX (hY.smul (-1)) n
  rwa [prediction_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h

/-- The strength of a pair at the origin. -/
def factor (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) : ℝ :=
  4 * Real.pi * axialCoefficient ν 0 (reach ξ) / (radius (displacement ξ) ^ 2 * twoPoint ν ξ)

theorem pair_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) :
    pair ν ξ 0 = factor ν ξ • ((fun σ : SpinConfiguration 2 => (σ 0).val 0 * (σ ξ).val 1) -
      fun σ : SpinConfiguration 2 => (σ 0).val 1 * (σ ξ).val 0) := by
  funext σ
  rw [pair, show (0 : Site) + ξ = ξ from zero_add ξ]
  rfl

/-- The factor in the unit of the pair is bounded by the inverse square
of the length, uniformly in the direction. -/
theorem factor_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : SpinPairMeasurement ν K Δ C B G) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ ξ : Site, reach ξ = m →
      (m : ℝ) ^ 2 * |factor ν ξ| ≤ A * (z (mesh m)).val ^ 2 := by
  have hC := coefficient_pos hB
  refine ⟨16 * Real.pi * (C + 1), by positivity, ?_⟩
  filter_upwards [unit_lower hν hS h, (hB.axial 0).eventually_lt_const (lt_add_one C),
    (hB.axial 0).eventually_const_lt hC, eventually_ge_atTop 2] with m hu ha ha' hm ξ hξ
  have hg := Threshold.twoPoint_pos hν ξ
  have hr : (m : ℝ) / 2 ≤ radius (displacement ξ) := by
    have h₁ := reach_lt ξ
    have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hξ] at h₁
    linarith only [h₁, h₂]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr' : 0 < radius (displacement ξ) := (half_pos hm').trans_le hr
  have hsq : (m : ℝ) ^ 2 ≤ 4 * radius (displacement ξ) ^ 2 := by nlinarith only [hr, hm']
  rw [factor, hξ, abs_of_pos (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
  have hπ := Real.pi_pos
  calc
    _ ≤ (4 * radius (displacement ξ) ^ 2) * (4 * Real.pi * (C + 1)) :=
      mul_le_mul hsq (mul_le_mul_of_nonneg_left ha.le (by positivity)) (by positivity)
        (by positivity)
    _ = 16 * Real.pi * (C + 1) * radius (displacement ξ) ^ 2 * 1 := by ring
    _ ≤ 16 * Real.pi * (C + 1) * radius (displacement ξ) ^ 2 *
        ((z (mesh m)).val ^ 2 * twoPoint ν ξ) :=
      mul_le_mul_of_nonneg_left (hu ξ hξ) (by positivity)
    _ = _ := by ring

/-- One bound for all radii beyond twice the length. -/
theorem start (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hB : SpinPairMeasurement ν K Δ C B G) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in atTop, ∀ ξ : Site, reach ξ = m → ∀ k : ℕ, 2 * m ≤ k →
      (m : ℝ) ^ 2 * prediction (pair ν ξ 0) k ≤ A := by
  obtain ⟨A, hA, ha⟩ := factor_bound hν hS h hB
  obtain ⟨D, hD, hc⟩ := WallGate.cost_inner ht
  obtain ⟨L, hL, hl⟩ := arm_scale_bound hν hS h hD (eventually_atTop.2 ⟨2, hc⟩) (p := 2)
    (by linarith only [h.upper]) (by norm_num)
  refine ⟨A * (2 * (L * 256)), by positivity, ?_⟩
  filter_upwards [ha, (Ratio.tendsto_atBot_of_vanishing mesh_vanishing).eventually hl,
    eventually_ge_atTop 8] with m hf hs hm ξ hξ k hk
  let r := m / 8
  have hr : 0 < r := Nat.div_pos hm (by norm_num)
  have h8 : 8 * r ≤ m := Nat.mul_div_le m 8
  have h16 : m ≤ 16 * r := by omega
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hv := mesh_val (by omega : 0 < m)
  have hr₁ : (1 / 16 : ℝ) ≤ (mesh m).val * (r : ℝ) := by
    rw [hv, inv_mul_eq_div, le_div_iff₀ hm']
    have : (m : ℝ) ≤ 16 * r := by exact_mod_cast h16
    linarith only [this]
  have hr₂ : (mesh m).val * (r : ℝ) ≤ 1 := by
    rw [hv, inv_mul_eq_div, div_le_one hm']
    exact_mod_cast (by omega : r ≤ m)
  have he := hs r (by rw [max_eq_left hr]; exact hr₂)
  rw [max_eq_left hr, armCost, ite_eq_right hr.ne'] at he
  have he' : (z (mesh m)).val ^ 2 * arm betaChi (box (r - 1)) 0 ^ 2 ≤ L * 256 := by
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hr₁ (by norm_num)).trans_eq ?_
    norm_num [Real.rpow_neg]
  have hp := fun i j => product_prediction (k := k) hr (hξ.symm ▸ h8) (by omega)
    (hξ.symm ▸ hk) i j (ξ := ξ)
  have hsub : prediction ((fun σ : SpinConfiguration 2 => (σ 0).val 0 * (σ ξ).val 1) -
      fun σ : SpinConfiguration 2 => (σ 0).val 1 * (σ ξ).val 0) k ≤
        2 * arm betaChi (box (r - 1)) 0 ^ 2 := by
    refine (prediction_sub_le ((coordinate_bounded 0 0).mul (coordinate_bounded ξ 1))
      ((coordinate_bounded 0 1).mul (coordinate_bounded ξ 0)) k).trans ?_
    rw [two_mul]
    exact add_le_add (hp 0 1) (hp 1 0)
  rw [pair_eq, prediction_smul, ← mul_assoc]
  calc
    _ ≤ (A * (z (mesh m)).val ^ 2) * (2 * arm betaChi (box (r - 1)) 0 ^ 2) :=
      mul_le_mul (hf ξ hξ) hsub (prediction_nonneg _ _) (by positivity)
    _ = A * (2 * ((z (mesh m)).val ^ 2 * arm betaChi (box (r - 1)) 0 ^ 2)) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
