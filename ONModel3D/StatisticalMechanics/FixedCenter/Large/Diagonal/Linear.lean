module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Monotone
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Tensor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The test at one site applied to a sum of single charges reads only the
coefficient at this site, uniform-phase-diagram/arm/diagonal.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

/-- The weight of the test, which vanishes with its derivative at both ends. -/
def bump : C(ℝ, ℝ) := ⟨fun u => u ^ 2 * (1 - u) ^ 2, by fun_prop⟩

theorem bump_apply (u : ℝ) : bump u = u ^ 2 * (1 - u) ^ 2 := rfl

theorem hasDerivAt_bump (u : ℝ) : HasDerivAt bump (-(u * tilt u)) u := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - u) * -1) u := by
    simpa using ((hasDerivAt_id' u).const_sub 1).fun_pow 2
  refine (h1.mul h2).congr_deriv ?_
  rw [tilt_apply]
  ring

/-- Integration by parts in the radius. -/
theorem probe_of_deriv {i : V} {f a : Field V}
    (h : ∀ r R s, HasDerivAt (fun t => f r (update R i t)) (a r (update R i s) +
      ∑ y ∈ near B g i, B i y * R y * (1 / 2 * (f (r + hop i y) (update R i s) +
        f (r + hop y i) (update R i s)))) s) (r : V → ℤ) (R : V → ℝ) :
    probe B g i f r R = R i * dilate i 0 bump a r R := by
  let q (u : ℝ) : ℝ := f r (update R i (R i * u))
  let q' (u : ℝ) : ℝ := (a r (update R i (R i * u)) +
      ∑ y ∈ near B g i, B i y * R y * (1 / 2 * (f (r + hop i y) (update R i (R i * u)) +
        f (r + hop y i) (update R i (R i * u))))) * R i
  have hq (u : ℝ) : HasDerivAt q (q' u) u := by
    have h1 : HasDerivAt (fun t : ℝ => R i * t) (R i) u := by
      simpa using (hasDerivAt_id' u).const_mul (R i)
    exact (h r R (R i * u)).comp u h1
  have hu : Continuous fun u : ℝ => update R i (R i * u) :=
    continuous_const.update i (continuous_const.mul continuous_id)
  have hq0 : Continuous q := (f r).continuous.comp hu
  have hq' : Continuous q' := (((a r).continuous.comp hu).add (continuous_finsetSum _ fun y _ =>
    continuous_const.mul (continuous_const.mul (((f _).continuous.comp hu).add
      ((f _).continuous.comp hu))))).mul continuous_const
  have hb : Continuous bump := bump.continuous
  have ht : Continuous fun u : ℝ => -(u * tilt u) := (continuous_id.mul tilt.continuous).neg
  have h0 : ∫ u in (0 : ℝ)..1, (-(u * tilt u) * q u + bump u * q' u) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hasDerivAt_bump u).mul (hq u))
      (((ht.mul hq0).add (hb.mul hq')).intervalIntegrable _ _)]
    simp [bump_apply]
  have h1 (u : ℝ) : u * ∑ D ∈ (ring B g i).powerset,
      coef B g i D u r R * freeze i u (total D) f r R =
        R i * (bump u * a r (update R i (R i * u))) - (-(u * tilt u) * q u + bump u * q' u) := by
    rw [sum_coef]
    simp only [freeze_apply, total, Finset.sum_empty, Finset.sum_singleton, add_zero]
    have h2 : ∑ y ∈ near B g i, half u * edge B i y r R *
        (f (r + hop i y) (update R i (R i * u)) + f (r + hop y i) (update R i (R i * u))) =
          2 * half u * R i * ∑ y ∈ near B g i, B i y * R y *
            (1 / 2 * (f (r + hop i y) (update R i (R i * u)) +
              f (r + hop y i) (update R i (R i * u)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      change half u * (B i y * (R i * R y)) * _ = _
      ring
    rw [h2, half_apply, bump_apply]
    ring
  have hc : Continuous fun u => R i * (bump u * a r (update R i (R i * u))) :=
    continuous_const.mul (hb.mul ((a r).continuous.comp hu))
  rw [probe_apply]
  simp only [h1]
  have h3 : ∫ u in (0 : ℝ)..1, (R i * (bump u * a r (update R i (R i * u))) -
      (-(u * tilt u) * q u + bump u * q' u)) =
        (∫ u in (0 : ℝ)..1, R i * (bump u * a r (update R i (R i * u)))) -
          ∫ u in (0 : ℝ)..1, (-(u * tilt u) * q u + bump u * q' u) :=
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (((ht.mul hq0).add (hb.mul hq')).intervalIntegrable _ _)
  rw [h3, h0, sub_zero, intervalIntegral.integral_const_mul, dilate_apply]
  simp only [add_zero]

theorem hasDerivAt_vacant (hB : Coupling B) {i : V} (hi : i ≠ g) (r : V → ℤ) (R : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => vacant B g r (update R i t))
      (∑ y ∈ near B g i, B i y * R y * (1 / 2 * (vacant B g (r + hop i y) (update R i s) +
        vacant B g (r + hop y i) (update R i s)))) s := by
  have h := hasDerivAt_value hB r (update R g 0) i s
  have h1 (t : ℝ) : update (update R g 0) i t = update (update R i t) g 0 := update_comm hi.symm _ _ _
  simp only [h1] at h
  refine h.congr_deriv ?_
  rw [near, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rw [update_of_ne hy.1]
    rfl
  · by_cases hg : y = g
    · subst hg
      rw [update_self]
      ring
    · rw [not_and, not_not] at hy
      rw [hy hg]
      ring

theorem probe_vacant (hB : Coupling B) {i : V} (hi : i ≠ g) : probe B g i (vacant B g) = 0 := by
  funext r
  ext R
  rw [probe_of_deriv (a := 0) (fun r R s => by
    refine (hasDerivAt_vacant hB hi r R s).congr_deriv ?_
    exact (zero_add _).symm), dilate_apply]
  simp

/-- The weighted integral of one charge over the radius at its site. -/
def reach (B : V → V → ℝ) (g : V) (i : V) : Field V :=
  (fun _ => ⟨fun R => R i, continuous_apply i⟩) * dilate i (hop i g) bump (vacant B g)

theorem probe_charges (hB : Coupling B) {i : V} (hi : i ≠ g) (w : V → ℝ) :
    probe B g i (charges B g w) = w i • reach B g i := by
  let a : Field V := fun r => w i • vacant B g (r + hop i g)
  have h (r : V → ℤ) (R : V → ℝ) (s : ℝ) : HasDerivAt (fun t => charges B g w r (update R i t))
      (a r (update R i s) + ∑ y ∈ near B g i, B i y * R y *
        (1 / 2 * (charges B g w (r + hop i y) (update R i s) +
          charges B g w (r + hop y i) (update R i s)))) s := by
    let Q := update R i s
    have hk (k : V) : HasDerivAt (fun t => w k * (update R i t k *
        vacant B g (r + hop k g) (update R i t)))
        (w k * ((if k = i then 1 else 0) * vacant B g (r + hop k g) Q + Q k *
          ∑ y ∈ near B g i, B i y * R y * (1 / 2 * (vacant B g (r + hop k g + hop i y) Q +
            vacant B g (r + hop k g + hop y i) Q)))) s := by
      have h1 : HasDerivAt (fun t => update R i t k) (if k = i then 1 else 0) s := by
        by_cases h : k = i
        · subst h
          simpa using hasDerivAt_id' s
        · simpa [h, update_of_ne h] using hasDerivAt_const s (R k)
      exact (h1.mul (hasDerivAt_vacant hB hi (r + hop k g) R s)).const_mul (w k)
    have h1 := HasDerivAt.fun_sum (u := Finset.univ.erase g) fun k _ => hk k
    refine h1.congr_deriv ?_
    have h2 : ∑ k ∈ Finset.univ.erase g, w k * ((if k = i then 1 else 0) *
        vacant B g (r + hop k g) Q) = a r Q := by
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, one_mul]
        rfl
      · intro k _ hk
        rw [ite_eq_right hk]
        ring
      · exact fun h => (h (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).elim
    have h3 : ∑ k ∈ Finset.univ.erase g, w k * (Q k * ∑ y ∈ near B g i, B i y * R y *
        (1 / 2 * (vacant B g (r + hop k g + hop i y) Q + vacant B g (r + hop k g + hop y i) Q))) =
          ∑ y ∈ near B g i, B i y * R y * (1 / 2 * (charges B g w (r + hop i y) Q +
            charges B g w (r + hop y i) Q)) := by
      simp only [charges_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
      rw [add_right_comm r (hop k g), add_right_comm r (hop k g)]
      ring
    rw [← h2, ← h3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
  funext r
  ext R
  rw [probe_of_deriv h]
  have h1 : dilate i 0 bump a = w i • dilate i (hop i g) bump (vacant B g) := by
    rw [← map_smul]
    funext r
    ext R
    rw [dilate_apply, dilate_apply]
    simp only [add_zero]
    rfl
  rw [h1]
  exact mul_left_comm _ _ _

/-- A test does not see the test of the charges at another site. -/
theorem probe_reach (hB : Coupling B) {i j : V} (hj : j ≠ g) (h : j ≠ i) (hn : i ∉ near B g j) :
    probe B g j (reach B g i) = 0 := by
  have h1 : FreeOf j (fun _ => ⟨fun R => R i, continuous_apply i⟩ : Field V) :=
    ⟨fun _ _ => rfl, fun _ R s => update_of_ne h.symm s R⟩
  rw [reach, probe_mul h1]
  obtain ⟨H, hH, h2⟩ := averages_probe (B := B) (g := g) j (sweep i (hop i g) bump (vacant B g))
  have h3 : H = 0 := by
    funext r
    ext p
    have h4 := hH p.1
    rw [slice_sweep, map_smul, probe_freeze h hn, probe_vacant hB hj, map_zero, smul_zero] at h4
    exact DFunLike.congr_fun (congrFun h4 r) p.2
  have h5 : probe B g j (dilate i (hop i g) bump (vacant B g)) = 0 := by
    refine h2.symm.trans ?_
    rw [h3]
    funext r
    ext R
    exact intervalIntegral.integral_zero
  rw [h5, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
