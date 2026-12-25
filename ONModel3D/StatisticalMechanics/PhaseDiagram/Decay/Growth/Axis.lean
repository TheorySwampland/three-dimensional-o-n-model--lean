module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Bond
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Radius

/-! The axial profiles of the charges, large-charge/tensorhardy.md, section on the
axial values: comparison with the axis, monotonicity, logarithmic convexity and
strict positivity, for every charge `k ≥ 1`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection signedPermutation
  exists_dist_eq_coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open Threshold (BoundaryState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {k : ℕ}

theorem charge_symm (h : BoundaryState β ν) (π : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ}
    (hε : ∀ a, ε a = 1 ∨ ε a = -1) (k : ℕ) (x : Site) :
    charge i j k ν (signedPermutation π ε x) = charge i j k ν x := by
  have ht := table_symm (i := i) (j := j) h π hε (.replicate k 0) (.replicate k x)
  have h0 : signedPermutation π ε 0 = 0 := by ext; simp [signedPermutation]
  rwa [Multiset.map_replicate, Multiset.map_replicate, h0, table_replicate h.stationary,
    table_replicate h.stationary, sub_zero, sub_zero] at ht

/-- All six half-axes carry the same profile. -/
theorem charge_single (h : BoundaryState β ν) (k : ℕ) (a : Fin 3) (t : ℤ) :
    charge i j k ν (Pi.single a t) = charge i j k ν (axis t.natAbs) := by
  let s : ℤ := if 0 ≤ t then 1 else -1
  have hs : s * t = (t.natAbs : ℤ) := by
    unfold s
    split <;> omega
  have he : signedPermutation (Equiv.swap 0 a) (fun _ => s) (Pi.single a t) = axis t.natAbs := by
    funext b
    simp only [signedPermutation, axis]
    by_cases hb : b = 0
    · simpa only [hb, Equiv.swap_apply_left, Pi.single_eq_same] using hs
    have hj : Equiv.swap 0 a b ≠ a :=
      fun e => hb ((Equiv.swap 0 a).injective (e.trans (Equiv.swap_apply_left 0 a).symm))
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hb, mul_zero]
  rw [← he]
  exact (charge_symm h _ (by intro; unfold s; split <;> simp) k _).symm

theorem axis_displacement (x : Site) (a : Fin 3) (K : ℤ) :
    (Normal.axis a).mirror K x - x = Pi.single a (K - 2 * x a) := by
  rw [Normal.axis_mirror]
  funext b
  by_cases hb : b = a
  · subst b
    simp [axisReflection]
    ring
  · simp [axisReflection, hb]

theorem axis_mirror_zero (a : Fin 3) (K : ℤ) : (Normal.axis a).mirror K 0 = Pi.single a K := by
  simpa using axis_displacement 0 a K

theorem exists_coord (x : Site) : ∃ a, (x a).natAbs = radius x := by
  obtain ⟨a, ha⟩ := exists_dist_eq_coord x 0
  refine ⟨a, ?_⟩
  rw [dist_zero_right, ← radius_cast, Pi.zero_apply, Int.cast_zero, sub_zero, ← Int.cast_abs,
    Int.abs_eq_natAbs] at ha
  exact_mod_cast ha.symm

/-- Reflect the two sites separately in a plane lying between them. -/
theorem charge_sq_le (h : BoundaryState β ν) (hij : i ≠ j) (hk : k ≠ 0) (x : Site) (a : Fin 3)
    {K : ℕ} (hx : (K : ℤ) ≤ 2 * x a) :
    charge i j k ν x ^ 2 ≤
      charge i j k ν (axis (2 * x a - K).natAbs) * charge i j k ν (axis K) := by
  have ht := table_mirror (P := .replicate k x) (M := 0) (P' := .replicate k 0) (M' := 0) h hij
    (Normal.axis a) (le_refl (K : ℤ)) (by simpa using hk) (by simp)
    (fun y hy => by
      rw [add_zero] at hy
      rw [Multiset.eq_of_mem_replicate hy]
      exact hx)
    (fun y hy => by
      rw [add_zero] at hy
      rw [Multiset.eq_of_mem_replicate hy, map_zero]
      exact Int.natCast_nonneg K)
  simp only [Multiset.map_zero, add_zero, zero_add, Multiset.map_replicate,
    table_replicate h.stationary, axis_displacement, axis_mirror_zero, charge_single h,
    zero_sub, charge_neg h.stationary, sub_zero, Int.natAbs_natCast] at ht
  rwa [← Int.natAbs_neg, neg_sub] at ht

theorem charge_anti (h : BoundaryState β ν) (hij : i ≠ j) (hk : k ≠ 0) :
    Antitone fun r : ℕ => charge i j k ν (axis r) := by
  intro r s hrs
  have ht := (Normal.axis 0).pair_antitone (reflected h).1 (k := 0)
    (finite_site (.replicate k 0 + 0)) (fun y hy => by
      rw [Set.mem_ofPred_eq, add_zero] at hy
      rw [Multiset.eq_of_mem_replicate hy]
      exact (map_zero (Normal.axis 0).ht).ge) (signal_local ν i j (.replicate k 0) 0) hrs
  have he (a : ℕ) := pair_signal (P := .replicate k 0) (M := 0) (P' := .replicate k 0) (M' := 0)
    h.isotropic hij (by simpa using hk) (by simp) (Normal.axis 0) 0 a
  rw [he, he] at ht
  simp only [Multiset.map_zero, add_zero, zero_add, Multiset.map_replicate,
    table_replicate h.stationary, axis_mirror_zero, charge_single h, sub_zero, zero_sub,
    Int.natAbs_neg, Int.natAbs_natCast] at ht
  exact (div_le_div_iff_of_pos_right zero_lt_two).mp ht

theorem charge_convex (h : BoundaryState β ν) (hij : i ≠ j) (hk : k ≠ 0) (r d : ℕ) :
    charge i j k ν (axis (r + d)) ^ 2 ≤
      charge i j k ν (axis r) * charge i j k ν (axis (r + 2 * d)) := by
  have ht := charge_sq_le (K := r) h hij hk (axis (r + d)) 0 (by simp [axis]; omega)
  have he : (2 * axis (r + d) 0 - (r : ℤ)).natAbs = r + 2 * d := by simp [axis]; omega
  rwa [he, mul_comm] at ht

theorem charge_le_axis (h : BoundaryState β ν) (hij : i ≠ j) (hk : k ≠ 0) (x : Site) :
    charge i j k ν x ≤ charge i j k ν (axis (radius x)) := by
  have hn := charge_nonneg h hij k
  have ha (y : Site) (a : Fin 3) (hy : 0 ≤ y a) :
      charge i j k ν y ≤ charge i j k ν (axis (y a).natAbs) := by
    have ht := charge_sq_le (K := (y a).natAbs) h hij hk y a (by omega)
    rw [show (2 * y a - ((y a).natAbs : ℤ)).natAbs = (y a).natAbs by omega, ← sq] at ht
    exact le_of_sq_le_sq ht (hn _)
  have hb (a : Fin 3) : charge i j k ν x ≤ charge i j k ν (axis (x a).natAbs) := by
    rcases le_total 0 (x a) with hx | hx
    · exact ha x a hx
    · simpa [charge_neg h.stationary] using ha (-x) a (by simpa using hx)
  obtain ⟨a, he⟩ := exists_coord x
  exact he ▸ hb a

/-- A summable profile is excluded, hence the first step is positive. -/
theorem axial_one_pos (h : BoundaryState β ν) (hij : i ≠ j) : 0 < charge i j 1 ν (axis 1) := by
  refine (charge_nonneg h hij 1 _).lt_of_ne' fun h0 => h.divergent ?_
  refine summable_of_ne_finset_zero (s := {0}) fun x hx => ?_
  have hx' : 1 ≤ radius x := Nat.one_le_iff_ne_zero.mpr
    (mt radius_eq_zero.mp (by simpa using hx))
  have hz : charge i j 1 ν x = 0 := le_antisymm
    (((charge_le_axis h hij one_ne_zero x).trans (charge_anti h hij one_ne_zero hx')).trans h0.le)
    (charge_nonneg h hij 1 x)
  rw [charge_one h.stationary h.isotropic] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

theorem charge_axis_pos (h : BoundaryState β ν) (hij : i ≠ j) (hk : k ≠ 0) (r : ℕ) :
    0 < charge i j k ν (axis r) := by
  have h1 := charge_step_pos h hij hk (axial_one_pos h hij)
  induction r with
  | zero => exact h1.trans_le (charge_anti h hij hk zero_le_one)
  | succ r hr =>
    cases r with
    | zero => exact h1
    | succ r =>
      have hc := (pow_pos hr 2).trans_le (charge_convex h hij hk r 1)
      exact pos_of_mul_pos_right hc (charge_nonneg h hij k _)

theorem axial_pos (h : BoundaryState β ν) (hij : i ≠ j) (r : ℕ) : 0 < axial i j ν r :=
  charge_axis_pos h hij one_ne_zero r

theorem axial_anti (h : BoundaryState β ν) (hij : i ≠ j) : Antitone (axial i j ν) :=
  charge_anti h hij one_ne_zero

theorem axial_convex (h : BoundaryState β ν) (hij : i ≠ j) (r d : ℕ) :
    axial i j ν (r + d) ^ 2 ≤ axial i j ν r * axial i j ν (r + 2 * d) :=
  charge_convex h hij one_ne_zero r d

theorem double_sq (h : BoundaryState β ν) (hij : i ≠ j) (r : ℕ) :
    double i j ν r ^ 2 = charge i j 2 ν (axis r) :=
  Real.sq_sqrt (charge_nonneg h hij 2 _)

theorem double_pos (h : BoundaryState β ν) (hij : i ≠ j) (r : ℕ) : 0 < double i j ν r :=
  Real.sqrt_pos.mpr (charge_axis_pos h hij two_ne_zero r)

theorem double_anti (h : BoundaryState β ν) (hij : i ≠ j) : Antitone (double i j ν) :=
  fun _ _ hrs => Real.sqrt_le_sqrt (charge_anti h hij two_ne_zero hrs)

theorem double_convex (h : BoundaryState β ν) (hij : i ≠ j) (r d : ℕ) :
    double i j ν (r + d) ^ 2 ≤ double i j ν r * double i j ν (r + 2 * d) := by
  refine le_of_sq_le_sq ?_ (mul_pos (double_pos h hij _) (double_pos h hij _)).le
  rw [mul_pow, double_sq h hij, double_sq h hij, double_sq h hij]
  exact charge_convex h hij two_ne_zero r d

theorem double_le_one (h : BoundaryState β ν) (hij : i ≠ j) (r : ℕ) : double i j ν r ≤ 1 :=
  Real.sqrt_le_one.mpr ((le_abs_self _).trans (abs_charge_le_one hij h.stationary 2 _))

/-- A logarithmically convex sequence decays at most as fast as before. -/
theorem convex_extend {g : ℕ → ℝ} (hp : ∀ r, 0 < g r)
    (hc : ∀ r d, g (r + d) ^ 2 ≤ g r * g (r + 2 * d)) (r d n : ℕ) :
    g (r + d) ^ (n + 1) ≤ g r ^ n * g (r + d + n * d) := by
  have hs (m : ℕ) : g (r + m * d) * g (r + d) ≤ g (r + (m + 1) * d) * g r := by
    induction m with
    | zero => rw [zero_mul, zero_add, one_mul, add_zero, mul_comm]
    | succ m hm =>
      have hi := hc (r + m * d) d
      rw [show r + m * d + d = r + (m + 1) * d by ring,
        show r + m * d + 2 * d = r + (m + 1 + 1) * d by ring] at hi
      refine le_of_mul_le_mul_left ?_ (hp (r + m * d))
      nlinarith [mul_le_mul_of_nonneg_left hm (hp (r + (m + 1) * d)).le,
        mul_le_mul_of_nonneg_right hi (hp r).le]
  induction n with
  | zero => simp
  | succ n hn =>
    have hi := hs (n + 1)
    rw [show r + (n + 1) * d = r + d + n * d by ring,
      show r + (n + 1 + 1) * d = r + d + (n + 1) * d by ring] at hi
    calc g (r + d) ^ (n + 1 + 1) = g (r + d) ^ (n + 1) * g (r + d) := pow_succ _ _
      _ ≤ g r ^ n * g (r + d + n * d) * g (r + d) := mul_le_mul_of_nonneg_right hn (hp _).le
      _ = g r ^ n * (g (r + d + n * d) * g (r + d)) := by ring
      _ ≤ g r ^ n * (g (r + d + (n + 1) * d) * g r) :=
        mul_le_mul_of_nonneg_left hi (pow_pos (hp r) n).le
      _ = _ := by ring

theorem axial_extend (h : BoundaryState β ν) (hij : i ≠ j) {r s : ℕ} (hs : s ≤ r) (n : ℕ) :
    axial i j ν r ^ (n + 1) ≤ axial i j ν s ^ n * axial i j ν (r + n * (r - s)) := by
  simpa only [Nat.add_sub_cancel' hs] using
    convex_extend (axial_pos h hij) (axial_convex h hij) s (r - s) n

theorem double_extend (h : BoundaryState β ν) (hij : i ≠ j) {r s : ℕ} (hs : s ≤ r) (n : ℕ) :
    double i j ν r ^ (n + 1) ≤ double i j ν s ^ n * double i j ν (r + n * (r - s)) := by
  simpa only [Nat.add_sub_cancel' hs] using
    convex_extend (double_pos h hij) (double_convex h hij) s (r - s) n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
