module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Velocity.Leg

/-! # Summation by parts for the central difference of one window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Velocity

open Critical NonGaussian MeasureTheory Stress Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid kernel_zero signal_eq)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

variable {n m : ℕ} {h : ℝ}

theorem weights_zero (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) {v : Fin m → Site}
    (hv : v ∉ grid m n h) : weights n h v = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, v k ∉ windowBox n h := by
    by_contra! ht
    exact hv (Fintype.mem_piFinset.mpr ht)
  exact Finset.prod_eq_zero (Finset.mem_univ k) (kernel_zero hn hh hℓ hk)

/-- A shift in the marked factor is a shift of the whole lattice configuration. -/
theorem slot_shift (i : Fin m) (j : Fin 3) (s : ℤ) (v : Fin m → Site) :
    slot (fun w => kernel n h (w - Pi.single j s)) n h i v =
      weights n h (v - Estimate.step i j s) := by
  rw [slot,weights,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · rw [Pi.sub_apply,Estimate.step,Pi.single_eq_same]
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [Pi.sub_apply,Estimate.step,Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk),sub_zero]

theorem step_norm (i : Fin m) (j : Fin 3) {s : ℤ} (hs : |s| ≤ 1) (k : Fin m) :
    ‖Estimate.step i j s k‖ ≤ 1 := by
  refine (norm_le_pi_norm (Estimate.step i j s) k).trans ?_
  rw [Estimate.step,Pi.norm_single,Pi.norm_single,Int.norm_eq_abs]
  exact_mod_cast hs

/-- A shifted window remains inside the enlarged region, so the summation index can be moved. -/
theorem shift_sum (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) (i : Fin m) (j : Fin 3)
    {s : ℤ} (hs : |s| ≤ 1) (S : (Fin m → Site) → ℝ) :
    ∑ v ∈ region m n h, slot (fun w => kernel n h (w - Pi.single j s)) n h i v * S v =
      ∑ v ∈ grid m n h, weights n h v * S (v + Estimate.step i j s) := by
  simp only [slot_shift]
  have ho (v : Fin m → Site) (hv : v ∉ region m n h) :
      weights n h (v - Estimate.step i j s) * S v = 0 := by
    rw [weights_zero hn hh hℓ,zero_mul]
    intro hg
    refine hv (Fintype.mem_piFinset.mpr fun k => mem_box_norm.mpr ?_)
    have hk := mem_box_norm.mp (Fintype.mem_piFinset.mp hg k)
    have ht := norm_le_norm_sub_add (v k) (Estimate.step i j s k)
    push_cast
    exact ht.trans (add_le_add hk (step_norm i j hs k))
  rw [← tsum_eq_sum (L := .unconditional _) ho,← (Equiv.addRight (Estimate.step i j s)).tsum_eq]
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  exact tsum_eq_sum fun v hv => by rw [weights_zero hn hh hℓ hv,zero_mul]

theorem slot_central (i : Fin m) (j : Fin 3) (v : Fin m → Site) :
    slot (central n h j) n h i v = (2*(mesh n).val)⁻¹ *
      (slot (fun w => kernel n h (w - Pi.single j 1)) n h i v -
        slot (fun w => kernel n h (w - Pi.single j (-1))) n h i v) := by
  have ha : v i - axisStep j = v i - Pi.single j 1 := rfl
  have hb : v i + axisStep j = v i - Pi.single j (-1) := by
    rw [Pi.single_neg,sub_neg_eq_add]
    rfl
  unfold slot central
  rw [ha,hb]
  ring

/-- Summation by parts moves the central difference to the marked spin. -/
theorem central_sum {ν : Mesh.Grid.Law} (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (l : Fin m → Fin 2) (x : Fin m → Site) (i : Fin m) (j : Fin 3) :
    Detector.point (mesh n) (x i) j *
      ∑ v ∈ region m n h, slot (central n h j) n h i v * spinMoment ν l (x+v) =
      ∑ v ∈ grid m n h, weights n h v * ((x i j:ℝ) / 2 * Ward.jump ν l (x+v) i j) := by
  have ha : (mesh n).val ≠ 0 := (mesh n).property.ne'
  simp only [slot_central,mul_assoc,sub_mul]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,
    shift_sum hn hh hℓ i j (by norm_num) (fun v => spinMoment ν l (x+v)),
    shift_sum hn hh hℓ i j (by norm_num) (fun v => spinMoment ν l (x+v)),
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Ward.jump,Detector.point,← add_assoc]
  field_simp

theorem drift_eq {ν : Mesh.Grid.Law} (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (l : Fin m → Fin 2) (x : Fin m → Site) :
    drift ν l x n h = ∑ i, ∑ j, Detector.point (mesh n) (x i) j *
      ∑ v ∈ region m n h, slot (central n h j) n h i v * spinMoment ν l (x+v) := by
  simp only [central_sum hn hh hℓ,drift,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Replacing the moving weight by the central difference costs one marked mass. -/
theorem slot_error {ν : Mesh.Grid.Law} {K E D : ℝ} (hn : 0 < n) (hh : 0 < h)
    (hℓ : 1 ≤ (n:ℝ)*h) (hE : 0 ≤ E) (hD : 0 ≤ D) (l : Fin m → Fin 2) (x : Fin m → Site)
    (hk : ∑ v ∈ windowBox n h, |kernel n h v| ≤ K) (i : Fin m) (j : Fin 3)
    (he : ∑ v ∈ wide n h, |moving n h j v - central n h j v| ≤ E)
    (hd : ∀ v : Fin m → Site, (∀ i, v i ∈ wide n h) → |spinMoment ν l (x+v)| ≤ D) :
    |(∑ v ∈ region m n h, slot (moving n h j) n h i v * spinMoment ν l (x+v)) -
      ∑ v ∈ region m n h, slot (central n h j) n h i v * spinMoment ν l (x+v)| ≤
      E * K^(m-1) * D := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ region m n h,
        |slot (fun w => moving n h j w - central n h j w) n h i v| * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
      rw [← sub_mul,abs_mul]
      refine (mul_le_mul_of_nonneg_left (hd v (Fintype.mem_piFinset.mp hv))
        (abs_nonneg _)).trans_eq ?_
      simp only [slot,sub_mul]
    _ ≤ _ := by
      rw [← Finset.sum_mul,slot_mass hn hh hℓ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul he
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hk _)
        (by positivity) hE) hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Velocity
end
