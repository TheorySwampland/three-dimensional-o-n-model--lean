module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Pin
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Path

/-!
# Matching bound in an aligned field

Extract one leg as an open path. The path either ends at the field or at
another leg, and the remaining legs live in the graph with smaller amplitudes.
Their normalized moment is largest at full amplitudes. The path that remains
is the magnetization of the leg or the transverse kernel between two legs.
Induction gives the matching polynomial with these two weights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick

open Finset MeasureTheory
open StatisticalMechanics StatisticalMechanics.Stiffness
open Stress.Fixed.Gap.Screen.Dose.Odd (bridge moment word leg partner extract bridge_vacuum)
open Stress.Fixed.Gap.Screen.Positive.Plane (matrix field scaled attenuate Z matrix_symm matrix_nonneg)
open Stiffness.Slab (act kernel)
open FixedCenter.Large.Wick (path matching matching_empty matching_insert)

variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq ι]
  (x y : E → V) {L : E → ℝ} {a : V → ℝ} {p : ι → V → ℝ}

/-- The normalized moment of the aligned legs. -/
def state (L : E → ℝ) (a : V → ℝ) (p : ι → V → ℝ) (s : Finset ι) : ℝ :=
  LeeYang.mean (act (N := 2) 0 x y L a) (cosine p s)

/-- The normalized moment at amplitudes r. -/
def profile (L : E → ℝ) (a : V → ℝ) (p : ι → V → ℝ) (s : Finset ι) (r : V → ℝ) : ℝ :=
  state x y (scaled x y L r) (attenuate r a) (fun i k => |r k| * p i k) s

omit [DecidableEq V] [DecidableEq ι] in
theorem profile_one (L : E → ℝ) (a : V → ℝ) (p : ι → V → ℝ) (s : Finset ι) :
    profile x y L a p s 1 = state x y L a p s := by
  have h₁ : scaled x y L 1 = L := by funext e; simp [scaled]
  have h₂ : attenuate 1 a = a := by funext i; simp [attenuate]
  have h₃ : (fun i k => |(1 : V → ℝ) k| * p i k) = p := by funext i k; simp
  rw [profile, h₁, h₂, h₃]

omit [DecidableEq V] in
theorem profile_mono (hL : 0 ≤ L) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) (s : Finset ι)
    {r t : V → ℝ} (hr : 0 ≤ r) (ht : r ≤ t) : profile x y L a p s r ≤ profile x y L a p s t := by
  have hh (k : V) : |r k| ≤ |t k| := by
    rw [abs_of_nonneg (hr k), abs_of_nonneg ((hr k).trans (ht k))]
    exact ht k
  exact cosine_mono x y (Stress.Fixed.Gap.Screen.Positive.Plane.scaled_nonneg x y hL r)
    (Stress.Fixed.Gap.Screen.Positive.Plane.scaled_mono x y hL hr ht)
    (Stress.Fixed.Gap.Screen.Positive.Plane.attenuate_nonneg ha r)
    (Stress.Fixed.Gap.Screen.Positive.Plane.attenuate_mono ha hr ht)
    (fun i k => mul_nonneg (abs_nonneg _) (hp i k))
    (fun i k => mul_le_mul_of_nonneg_right (hh k) (hp i k)) s

omit [DecidableEq V] in
theorem profile_nonneg (hL : 0 ≤ L) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) (s : Finset ι) (r : V → ℝ) :
    0 ≤ profile x y L a p s r :=
  cosine_nonneg x y (Stress.Fixed.Gap.Screen.Positive.Plane.scaled_nonneg x y hL r)
    (Stress.Fixed.Gap.Screen.Positive.Plane.attenuate_nonneg ha r)
    (fun i k => mul_nonneg (abs_nonneg _) (hp i k)) s

omit [DecidableEq ι] in
/-- The radial moment is the vacuum times the normalized moment. -/
theorem moment_profile (L : E → ℝ) (a : V → ℝ) (p : ι → V → ℝ) (s : Finset ι) (r : V → ℝ) :
    moment (matrix x y L) (field a 0) (fun _ => 0) p s r =
      profile x y L a p s r * Predict.vacuum (matrix x y L) (field a 0) r := by
  have hz := Stress.Fixed.Gap.Screen.Positive.Plane.Z_pos x y (scaled x y L r) (attenuate r a) 0
  have he (σ : V → Spin 2) : Predict.action (matrix x y L) (field a 0) (Predict.joined (r, σ)) =
      act (N := 2) 0 x y (scaled x y L r) (attenuate r a) σ := by
    rw [Stress.Fixed.Gap.Screen.Positive.Plane.energy_scaled,
      Stress.Fixed.Gap.Screen.Positive.Plane.attenuate_zero,
      Stress.Fixed.Gap.Screen.Positive.Plane.action_zero]
  have hw (σ : V → Spin 2) : word (fun _ => 0) p s (Predict.joined (r, σ)) =
      cosine (fun i k => |r k| * p i k) s σ := by
    refine prod_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    change p i k * (|r k| * (σ k).val 0) = _
    ring
  rw [Stress.Fixed.Gap.Screen.Positive.Plane.vacuum_eq,
    Stress.Fixed.Gap.Screen.Positive.Plane.attenuate_zero, mul_left_comm, moment, Predict.shell,
    Predict.total]
  refine congrArg (_ * ·) ?_
  simp only [he, hw]
  rw [profile, state, LeeYang.mean, Z, Stress.Fixed.Gap.Screen.Positive.Plane.action_zero,
    div_mul_cancel₀]
  rw [Z, Stress.Fixed.Gap.Screen.Positive.Plane.action_zero] at hz
  exact hz.ne'

/-- A path next to the remaining legs costs at most their full moment. -/
theorem bridge_state (hL : 0 ≤ L) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) (s : Finset ι)
    {b q : V → ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    bridge (matrix x y L) b q (moment (matrix x y L) (field a 0) (fun _ => 0) p s) 1 ≤
      state x y L a p s *
        bridge (matrix x y L) b q (Predict.vacuum (matrix x y L) (field a 0)) 1 := by
  rw [bridge, bridge, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hb i)
  rw [← profile_one]
  refine Color.path_le_mul (matrix_nonneg x y hL) (fun _ _ => le_rfl)
    (fun j => continuous_const.mul Predict.continuous_vacuum)
    (fun j => continuous_const.mul (Stress.Fixed.Gap.Screen.Dose.Odd.continuous_moment _ _ _))
    (fun j r => mul_nonneg (hq j) (Predict.vacuum_nonneg _))
    (fun r _ => profile_nonneg x y hL ha hp s r) (fun r hr k t ht => ?_) (fun j r _ => ?_) i
    fun _ => zero_le_one
  · refine profile_mono x y hL ha hp s (Color.update_nonneg' hr ht.1) fun z => ?_
    by_cases hz : z = k
    · subst z
      simpa using ht.2
    · rw [Function.update_of_ne hz]
  · rw [Pi.mul_apply, Pi.mul_apply, moment_profile]
    exact (mul_left_comm _ _ _).le

omit [DecidableEq ι] in
theorem moment_one (L : E → ℝ) (a : V → ℝ) (p : ι → V → ℝ) (s : Finset ι) :
    moment (matrix x y L) (field a 0) (fun _ => 0) p s 1 = state x y L a p s * Z x y L a 0 := by
  rw [moment_profile, profile_one, Stress.Fixed.Gap.Screen.Positive.Plane.vacuum_one]

/-- One leg against the field or against another leg. -/
theorem state_insert (hL : 0 ≤ L) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) {s : Finset ι} {j : ι}
    (hj : j ∉ s) :
    state x y L a p (insert j s) ≤ state x y L a p {j} * state x y L a p s +
      ∑ t ∈ s, (∑ i, p j i * ∑ k, p t k * kernel (N := 2) 0 1 x y L a i k) *
        state x y L a p (s.erase t) := by
  have hz := Stress.Fixed.Gap.Screen.Positive.Plane.Z_pos x y L a 0
  have hf (i : V) : field a 0 i (0 : Fin (2 : ℕ+)) = a i :=
    Stress.Fixed.Gap.Screen.Dose.Odd.axis_zero a 0 i
  have hq (t : ι) : partner (fun _ => (0 : Fin (2 : ℕ+))) p 0 t = p t := by
    funext k
    exact ite_eq_left rfl
  have he (s : Finset ι) (hj : j ∉ s) := extract (h := field a 0) (matrix_symm x y L)
    (fun _ => (0 : Fin (2 : ℕ+))) p hj 1
  have h₀ : moment (matrix x y L) (field a 0) (fun _ => 0) p ∅ =
      Predict.vacuum (matrix x y L) (field a 0) := by
    unfold moment word Predict.vacuum
    simp only [prod_empty]
  have h₁ := he ∅ (notMem_empty j)
  rw [sum_empty, add_zero, h₀, insert_empty_eq, moment_one] at h₁
  have h₂ := he s hj
  rw [moment_one] at h₂
  refine le_of_mul_le_mul_right (h₂.trans_le ?_) hz
  rw [add_mul, sum_mul]
  refine add_le_add ?_ (sum_le_sum fun t _ => ?_)
  · refine (bridge_state x y hL ha hp s (hp j) fun i => ?_).trans_eq ?_
    · change 0 ≤ field a 0 i 0
      rw [hf]
      exact ha i
    · rw [← h₁]
      ring
  · rw [hq]
    refine (bridge_state x y hL ha hp (s.erase t) (hp j) (hp t)).trans_eq ?_
    rw [bridge_vacuum]
    ring

omit [DecidableEq V] in
theorem kernel_sum_nonneg (hL : 0 ≤ L) {b q : V → ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    0 ≤ ∑ i, b i * ∑ k, q k * kernel (N := 2) 0 1 x y L a i k :=
  sum_nonneg fun i _ => mul_nonneg (hb i) (sum_nonneg fun k _ => mul_nonneg (hq k)
    (Stiffness.Slab.kernel_nonneg (by decide) hL i k))

/-- The matching bound for the aligned legs. -/
theorem state_matching (hL : 0 ≤ L) (ha : 0 ≤ a) (hp : ∀ i, 0 ≤ p i) {m : ι → ℝ}
    {Q : ι → ι → ℝ} (hm : ∀ i, state x y L a p {i} ≤ m i)
    (hQ : ∀ j t, (∑ i, p j i * ∑ k, p t k * kernel (N := 2) 0 1 x y L a i k) ≤ Q j t)
    (hQ' : ∀ i j, Q i j = Q j i) (s : Finset ι) : state x y L a p s ≤ matching m Q s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [matching_empty, state, LeeYang.mean, div_le_one (LeeYang.partition_pos
        (Stiffness.Slab.continuous_act _ _ _ _ _))]
      simp only [cosine, prod_empty, one_mul, LeeYang.partition, le_refl]
    · have ht : j ∉ s.erase j := notMem_erase j s
      have hs : insert j (s.erase j) = s := insert_erase hj
      have hn (s : Finset ι) : 0 ≤ state x y L a p s := cosine_nonneg x y hL ha hp s
      have hc := erase_ssubset hj
      rw [← hs, matching_insert hQ' ht]
      refine (state_insert x y hL ha hp ht).trans (add_le_add ?_ (sum_le_sum fun t _ => ?_))
      · exact mul_le_mul (hm j) (ih _ hc) (hn _) ((hn _).trans (hm j))
      · have hk := kernel_sum_nonneg x y (a := a) hL (hp j) (hp t)
        exact mul_le_mul (hQ j t) (ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset t _) hc))
          (hn _) (hk.trans (hQ j t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
end
