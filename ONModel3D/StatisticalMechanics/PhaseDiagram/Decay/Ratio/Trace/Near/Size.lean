module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Reflected
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Mass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Power.Label

/-! The two-point functions of windows near the origin with their mirror images, and with a
window of height `D ^ (-5 / 2)`, from the infrared bound of a boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open Finset MeasureTheory
open Duration (Window windowed two)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {k : Fin 3} {up : Bool} {h : ℤ} {A B : ℝ} {D : ℕ} {f g q : Window}

/-- A nonnegative window on the box of radius `D / 4` of total mass at most `A`. -/
structure IsLeg (D : ℕ) (A : ℝ) (f : Window) : Prop where
  nonneg : 0 ≤ f
  support : f.support ⊆ box (D / 4)
  total : (f.sum fun _ a => a) ≤ A

/-- The mirror image of a window. -/
def image (k : Fin 3) (h : ℤ) (f : Window) : Window := f.mapDomain ((Normal.axis k).mirror h)

theorem image_nonneg (hf : 0 ≤ f) : 0 ≤ image k h f := by
  classical
  intro y
  rw [image, Finsupp.mapDomain, Finsupp.sum_apply]
  refine sum_nonneg fun x _ => ?_
  beta_reduce
  rw [Finsupp.single_apply]
  split_ifs
  · exact hf x
  · exact le_rfl

theorem image_total (f : Window) : ((image k h f).sum fun _ a => a) = f.sum fun _ a => a :=
  Finsupp.sum_mapDomain_index (by simp) (by simp)

theorem two_flip (f g : Window) : two i j ν f g = two i j ν g f := Duration.Power.windowed_flip _ _

theorem two_image (hr : QFTInfra.LatticeMaximalCorrelation.IsReflectionPositiveState ν.toMeasure)
    (f g : Window) : two i j ν (image k h f) (image k h g) = two i j ν f g := by
  have h1 := Growth.integral_preserving ((Normal.axis k).mirror_preserving hr h)
    (Complex.continuous_re.comp (Duration.continuous_spread i j {f} {g}))
  rw [two, two, Duration.windowed_re, Duration.windowed_re]
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h1
  simp only [Function.comp_apply, Duration.spread, Multiset.map_singleton, Multiset.prod_singleton,
    image, window_map]

theorem total_nonneg (hf : 0 ≤ f) : 0 ≤ f.sum fun _ a => a := sum_nonneg fun x _ => hf x

theorem charge_le (hs : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) (x : Site) :
    charge i j 1 ν x ≤ 375 / (1 + ‖x‖) := by
  rw [Growth.charge_one hs.stationary hs.isotropic]
  have hN' : (2:ℝ) / N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast N.pos)]
    exact_mod_cast hN
  obtain ⟨h5, h6⟩ := hs.point x
  rw [dist_zero_right] at h6
  exact (mul_le_mul hN' h6 h5 zero_le_one).trans_eq (one_mul _)

/-- A window against a mirror image. -/
theorem far_le (hs : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) (hD : 1 ≤ D)
    (hf : IsLeg D A f) (hg : IsLeg D B g) :
    two i j ν f (image k (height up D) g) ≤ 750 / D * (A * B) := by
  classical
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hA := (total_nonneg hf.nonneg).trans hf.total
  refine (two_le_total hs.stationary (B := 750 / D) hf.nonneg (image_nonneg hg.nonneg) ?_).trans ?_
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    have h1 := mem_box.mp (hf.support hx) k
    have h2 := mem_box.mp (hg.support hz) k
    set θ := (Normal.axis k).mirror (height up D)
    have h3 : (θ z) k = height up D - z k := by
      change z k + (height up D - 2 * z k) * (Pi.single k 1 : Site) k = _
      rw [Pi.single_eq_same]
      ring
    have h4 : (D:ℝ) ≤ 2 * ‖θ z - x‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ k) zero_le_two)
      rw [Pi.sub_apply, h3, Int.norm_eq_abs, ← Int.cast_abs]
      have : (D:ℤ) ≤ 2 * |height up D - z k - x k| := by
        rcases abs_cases (height up D - z k - x k) with h | h <;> rw [h.1] <;> cases up <;>
          simp only [height] at h ⊢ <;> simp at h ⊢ <;> omega
      exact_mod_cast this
    refine (charge_le hs hN _).trans ?_
    rw [div_le_div_iff₀ (by positivity) hD0]
    linarith
  · rw [image_total]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hf.total hg.total (total_nonneg hg.nonneg) hA)
      (by positivity)

theorem rad_le_norm (x : Site) : (Radial.rad x : ℝ) ≤ ‖x‖ := by
  obtain ⟨k, hk⟩ := Radial.exists_rad x
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm x k)
  rw [← hk, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem row_le (hs : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) (hD : 1 ≤ D) {y : Site}
    (hy : y ∈ box (D / 4)) : ∑ x ∈ box (D / 4), charge i j 1 ν (y - x) ≤ 46875 * (D:ℝ) ^ 2 := by
  classical
  set n := Nat.log 2 D
  have h1 : 2 ^ n ≤ D := Nat.pow_log_le_self 2 (by omega)
  have h2 : D < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have h3 : ∀ x ∈ box (D / 4), y - x ∈ box (2 ^ n) := fun x hx => mem_box.mpr fun k => by
    have a1 := mem_box.mp hx k
    have a2 := mem_box.mp hy k
    rw [pow_succ] at h2
    have a3 : (D:ℤ) < 2 ^ n * 2 := by exact_mod_cast h2
    rw [Pi.sub_apply]
    push_cast at a1 a2 ⊢
    omega
  calc _ ≤ ∑ x ∈ box (D / 4), 375 * (1 / (1 + (Radial.rad (y - x) : ℝ))) :=
        sum_le_sum fun x _ => (charge_le hs hN _).trans (by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (by linarith [rad_le_norm (y - x)]))
    _ = 375 * ∑ z ∈ (box (D / 4)).image (fun x => y - x), 1 / (1 + (Radial.rad z : ℝ)) := by
        rw [sum_image fun a _ b _ he => sub_right_injective he, mul_sum]
    _ ≤ 375 * ∑ z ∈ box (2 ^ n), 1 / (1 + (Radial.rad z : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => by positivity)
          (by norm_num)
        exact image_subset_iff.mpr h3
    _ ≤ 375 * (125 * (4:ℝ) ^ n) := mul_le_mul_of_nonneg_left (Radial.inverse_box n) (by norm_num)
    _ ≤ _ := by
        have h4 : (4:ℝ) ^ n ≤ (D:ℝ) ^ 2 := by
          have : (4:ℝ) ^ n = ((2:ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [this]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) 2
        linarith

/-- A flat window against a window near the origin. -/
theorem close_le (hs : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) (hij : i ≠ j) (hD : 1 ≤ D)
    (hh : ∀ x, √(D : ℝ) ^ 5 * q x ≤ 1) (hqs : q.support ⊆ box (D / 4))
    (hf : IsLeg D A f) : two i j ν q f ≤ 46875 * (A / √(D:ℝ)) := by
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hr : 0 < √(D:ℝ) := Real.sqrt_pos.mpr hD0
  have hr2 : √(D:ℝ) ^ 2 = D := Real.sq_sqrt hD0.le
  have hc (x : Site) : 0 ≤ charge i j 1 ν x := Growth.charge_nonneg hs hij 1 x
  have hq' (x : Site) : q x ≤ (√(D:ℝ) ^ 5)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hh x
  rw [two_sum hs.stationary, sum_comm]
  calc _ ≤ ∑ y ∈ f.support, f y * ((√(D:ℝ) ^ 5)⁻¹ * (46875 * (D:ℝ) ^ 2)) := by
        refine sum_le_sum fun y hy => ?_
        calc _ ≤ ∑ x ∈ q.support, f y * ((√(D:ℝ) ^ 5)⁻¹ * charge i j 1 ν (y - x)) :=
              sum_le_sum fun x _ => by
                have := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hq' x) (hc (y - x))) (hf.nonneg y)
                linarith
          _ = f y * ((√(D:ℝ) ^ 5)⁻¹ * ∑ x ∈ q.support, charge i j 1 ν (y - x)) := by
              rw [mul_sum, mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((sum_le_sum_of_subset_of_nonneg hqs fun x _ _ => hc _).trans
                (row_le hs hN hD (hf.support hy))) (by positivity)) (hf.nonneg y)
    _ = (f.sum fun _ a => a) * (46875 / √(D:ℝ)) := by
        rw [Finsupp.sum, sum_mul]
        refine sum_congr rfl fun y _ => ?_
        congr 1
        rw [← hr2, Real.sqrt_sq hr.le]
        field_simp
    _ ≤ A * (46875 / √(D:ℝ)) := mul_le_mul_of_nonneg_right hf.total (by positivity)
    _ = _ := by ring

/-- A window of height `D ^ (-5 / 2)` has mass at most `√D`. -/
theorem flat_leg (hD : 2 ≤ D) (hq : 0 ≤ q) (hh : ∀ x, √(D : ℝ) ^ 5 * q x ≤ 1)
    (hqs : q.support ⊆ box (D / 4)) : IsLeg D √(D:ℝ) q := by
  refine ⟨hq, hqs, ?_⟩
  have hD0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hr : 0 < √(D:ℝ) := Real.sqrt_pos.mpr hD0
  have hr2 : √(D:ℝ) ^ 2 = D := Real.sq_sqrt hD0.le
  have h1 : (q.sum fun _ a => a) ≤ (flat D (D / 4)).sum fun _ a => a := by
    rw [Finsupp.sum, Finsupp.sum, sum_subset hqs fun x _ hx => Finsupp.notMem_support_iff.mp hx,
      sum_subset (flat_support D (D / 4)) fun x _ hx => Finsupp.notMem_support_iff.mp hx]
    refine sum_le_sum fun x hx => ?_
    rw [flat_apply, ite_eq_left hx, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hh x
  refine h1.trans ?_
  rw [flat_total, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h2 : (2 * ((D / 4 : ℕ) : ℝ) + 1) ≤ √(D:ℝ) ^ 2 := by
    rw [hr2]
    exact_mod_cast (show 2 * (D / 4) + 1 ≤ D by omega)
  calc _ ≤ (√(D:ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
