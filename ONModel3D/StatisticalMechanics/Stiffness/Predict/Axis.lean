module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Leg
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Bound
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Path
import Mathlib.Tactic

/-! Readings given exactly by the marked open paths, continuity/real-wick.md, lines
23–27. The mean of a spin sums the paths which end at a field, and the pair
function of an axis without field is the kernel of the paths. The kernel is the
common mean of the marked Ising kernels, continuity/scalar-variance/transport.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function FixedCenter.Large.Wick
open LeeYang (prior)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {f g : (V → SpinSpace N) → ℝ}

theorem shell_add (hf : Continuous f) (hg : Continuous g) (r : V → ℝ) :
    shell J h (fun y => f y + g y) r = shell J h f r + shell J h g r := by
  simp only [shell, total, add_mul]
  rw [integral_add (integrable_total hf r) (integrable_total hg r), mul_add]

theorem shell_const_mul (c : ℝ) (f : (V → SpinSpace N) → ℝ) (r : V → ℝ) :
    shell J h (fun y => c * f y) r = c * shell J h f r := by
  simp only [shell, total, mul_assoc, integral_const_mul]
  ring

theorem shell_const (c : ℝ) (r : V → ℝ) : shell J h (fun _ => c) r = c * vacuum J h r := by
  have := shell_const_mul (J := J) (h := h) c (fun _ => 1) r
  simp only [mul_one] at this
  exact this

theorem shell_sum {ι : Type*} (s : Finset ι) {f : ι → (V → SpinSpace N) → ℝ}
    (hf : ∀ k, Continuous (f k)) (r : V → ℝ) :
    shell J h (fun y => ∑ k ∈ s, f k y) r = ∑ k ∈ s, shell J h (f k) r := by
  simp only [shell, total, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => integrable_total (hf k) r, Finset.mul_sum]

theorem inner_force (v : SpinSpace N) (y : V → SpinSpace N) (i : V) :
    ⟪v, force J h y i⟫_ℝ = ⟪v, h i⟫_ℝ + ∑ x, J i x * ⟪v, y x⟫_ℝ := by
  simp only [force, inner_add_right, inner_sum, real_inner_smul_right]

omit [Fintype V] in
theorem continuous_spin (v : SpinSpace N) (x : V) : Continuous fun y : V → SpinSpace N => ⟪v, y x⟫_ℝ :=
  continuous_const.inner (continuous_apply x)

variable [DecidableEq V]

/-- Every mean spin is a sum of paths which end at a field. -/
theorem shell_spin (hJ : ∀ x y, J x y = J y x) (v : SpinSpace N) (i : V) (r : V → ℝ) :
    shell J h (fun y => ⟪v, y i⟫_ℝ) r = ∑ x, ⟪v, h x⟫_ℝ * openPath J h i x r := by
  have cJ (i x : V) : Continuous fun y : V → SpinSpace N => J i x * ⟪v, y x⟫_ℝ :=
    continuous_const.mul (continuous_spin v x)
  have hs (i : V) : shell J h (fun y => ⟪v, y i⟫_ℝ) = sweep i fun r =>
      ⟪v, h i⟫_ℝ * vacuum J h r + ∑ x, J i x * shell J h (fun y => ⟪v, y x⟫_ℝ) r := by
    have h1 := shell_leg (h := h) hJ (f := fun _ => 1) (f' := fun _ => 0) continuous_const i
      continuous_const (fun y => hasFDerivAt_const (1:ℝ) (y i)) v
    simp only [mul_one, one_mul, zero_apply, zero_add, inner_force] at h1
    rw [h1]
    refine congrArg (sweep i) (funext fun r => ?_)
    rw [shell_add continuous_const (continuous_finsetSum _ fun x _ => cJ i x), shell_const,
      shell_sum _ (cJ i)]
    simp only [shell_const_mul]
  have hc (i : V) : Continuous fun r => ⟪v, h i⟫_ℝ * vacuum J h r :=
    continuous_const.mul continuous_vacuum
  have h1 := path_unique (f := fun i => shell J h fun y => ⟪v, y i⟫_ℝ) hc
    (fun i => continuous_shell (continuous_spin v i)) hs i
  have h2 : (fun i r => ⟪v, h i⟫_ℝ * vacuum J h r) = fun i r =>
      ∑ x, ⟪v, h x⟫_ℝ * Mark.pin (vacuum J h) x i r := by
    funext i r
    simp [Mark.pin]
  have cp (x i : V) : Continuous fun r => ⟪v, h x⟫_ℝ * Mark.pin (vacuum J h) x i r :=
    continuous_const.mul (continuous_pin_vacuum x i)
  rw [congrFun h1 r, h2, Mark.path_sum _ cp]
  exact Finset.sum_congr rfl fun x _ => Mark.path_const_mul _ (continuous_pin_vacuum x) i r

/-- An axis without field is read by the open paths, against any second axis. -/
theorem shell_pair (hJ : ∀ x y, J x y = J y x) {e : SpinSpace N} (he : ∀ x, ⟪e, h x⟫_ℝ = 0)
    (w : SpinSpace N) (i j : V) (r : V → ℝ) :
    shell J h (fun y => ⟪e, y i⟫_ℝ * ⟪w, y j⟫_ℝ) r = ⟪e, w⟫_ℝ * openPath J h i j r := by
  have hs (i : V) : shell J h (fun y => ⟪e, y i⟫_ℝ * ⟪w, y j⟫_ℝ) = sweep i fun r =>
      ⟪e, w⟫_ℝ * Mark.pin (vacuum J h) j i r +
        ∑ x, J i x * shell J h (fun y => ⟪e, y x⟫_ℝ * ⟪w, y j⟫_ℝ) r := by
    have hd (y : V → SpinSpace N) : HasFDerivAt (fun z => ⟪w, update y i z j⟫_ℝ)
        (if j = i then innerSL ℝ w else 0) (y i) := by
      by_cases hj : j = i
      · subst hj
        simp only [update_self, ite_true]
        exact (innerSL ℝ w).hasFDerivAt
      · simpa [hj] using hasFDerivAt_const ⟪w, y j⟫_ℝ (y i)
    have h1 := shell_leg (h := h) hJ (f := fun y => ⟪w, y j⟫_ℝ)
      (f' := fun _ => if j = i then innerSL ℝ w else 0) continuous_const i (continuous_spin w j) hd e
    rw [h1]
    refine congrArg (sweep i) (funext fun r => ?_)
    have e1 (y : V → SpinSpace N) : (if j = i then innerSL ℝ w else 0) e +
        ⟪w, y j⟫_ℝ * ⟪e, force J h y i⟫_ℝ = (if i = j then ⟪e, w⟫_ℝ else 0) +
          ∑ x, J i x * (⟪e, y x⟫_ℝ * ⟪w, y j⟫_ℝ) := by
      rw [inner_force, he, zero_add, Finset.mul_sum]
      congr 1
      · by_cases hj : j = i
        · subst hj
          simp [real_inner_comm]
        · simp [hj, Ne.symm hj]
      · exact Finset.sum_congr rfl fun x _ => by ring
    have hc (x : V) : Continuous fun y : V → SpinSpace N => J i x * (⟪e, y x⟫_ℝ * ⟪w, y j⟫_ℝ) :=
      continuous_const.mul ((continuous_spin e x).mul (continuous_spin w j))
    simp only [e1]
    rw [shell_add continuous_const (continuous_finsetSum _ fun x _ => hc x), shell_const,
      shell_sum _ hc]
    simp only [shell_const_mul]
    congr 1
    unfold Mark.pin
    split_ifs <;> simp
  have hc (i : V) : Continuous fun r => ⟪e, w⟫_ℝ * Mark.pin (vacuum J h) j i r :=
    continuous_const.mul (continuous_pin_vacuum j i)
  have h1 := path_unique (f := fun i => shell J h fun y => ⟪e, y i⟫_ℝ * ⟪w, y j⟫_ℝ) hc
    (fun i => continuous_shell ((continuous_spin e i).mul (continuous_spin w j))) hs i
  rw [congrFun h1 r]
  exact Mark.path_const_mul _ (continuous_pin_vacuum j) i r

/-- The mean of a spin in arbitrary fields. -/
theorem mean_spin (hJ : ∀ x y, J x y = J y x) (v : SpinSpace N) (i : V) :
    LeeYang.mean (energyOf J h) (fun σ => ⟪v, (σ i).val⟫_ℝ) =
      ∑ x, openKernel J h i x * ⟪v, h x⟫_ℝ := by
  have hZ : 0 < vacuum J h 1 := vacuum_pos fun _ => one_ne_zero
  have h1 := shell_spin (h := h) hJ v i 1
  rw [shell_one, mul_comm, ← eq_div_iff hZ.ne', Finset.sum_div] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun x _ => by rw [openKernel]; ring

/-- The pair function of an axis without field, continuity/real-wick.md, line 27. -/
theorem mean_pair (hJ : ∀ x y, J x y = J y x) {e : SpinSpace N} (he : ∀ x, ⟪e, h x⟫_ℝ = 0)
    (w : SpinSpace N) (i j : V) :
    LeeYang.mean (energyOf J h) (fun σ => ⟪e, (σ i).val⟫_ℝ * ⟪w, (σ j).val⟫_ℝ) =
      ⟪e, w⟫_ℝ * openKernel J h i j := by
  have hZ : 0 < vacuum J h 1 := vacuum_pos fun _ => one_ne_zero
  have h1 := shell_pair (h := h) hJ he w i j 1
  rw [shell_one, mul_comm, ← eq_div_iff hZ.ne'] at h1
  rw [h1, openKernel, mul_div_assoc]

/-- The kernel agrees with the mean kernel of the marked Ising paths, which is the
same for every unit axis. -/
theorem openKernel_eq_mark (hJ : ∀ x y, 0 ≤ J x y) (i j : V) :
    openKernel J h i j = Mark.openKernel J h i j := by
  let g (i : V) : (V → ℝ) → ℝ := Mark.pin (vacuum J h) j i
  let k (i : V) : (V → ℝ) → ℝ := Mark.shellMean fun x => if i = j then Real.exp (Mark.action J h x) else 0
  have hg (i) : Continuous (g i) := continuous_pin_vacuum j i
  have hk (i) : Continuous (k i) :=
    Mark.continuous_shellMean (Mark.continuous_at_site Mark.continuous_action.rexp j i)
  have he (i : V) (r : V → ℝ) (hr : ∀ x, 0 ≤ r x) : g i r = k i r := by
    have h1 : radius N r = Mark.tone N r := Finset.prod_congr rfl fun x _ => by
      rw [radial, abs_of_nonneg (hr x)]
    have h2 (σ : V → Spin N) : joined (r, σ) = FixedCenter.Large.Response.scale r σ := by
      funext x
      simp only [joined, FixedCenter.Large.Response.scale, abs_of_nonneg (hr x)]
    by_cases hij : i = j
    · simp only [g, k, Mark.pin, Mark.shellMean, hij, ite_true, vacuum, shell, total, h1, h2, one_mul]
      rfl
    · simp [g, k, Mark.pin, Mark.shellMean, hij]
  have key {a b : V → (V → ℝ) → ℝ} (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
      (hb0 : ∀ i r, 0 ≤ b i r) (hab : ∀ i r, (∀ x, 0 ≤ r x) → a i r = b i r) :
      path J a i 1 ≤ path J b i 1 := by
    have h2 := Color.path_le_mul (J := J) (J' := J) (ρ := fun _ => 1) hJ (fun _ _ => le_rfl) hb ha hb0
      (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
      (fun i r hr => by rw [one_mul, hab i r hr]) i (r := 1) fun _ => zero_le_one
    rwa [one_mul] at h2
  have hz : path J k i 1 = path J g i 1 := by
    refine le_antisymm (key hk hg (pin_vacuum_nonneg j) fun i r hr => (he i r hr).symm) ?_
    have h2 := key (a := fun i r => g i r + (-1) * k i r) (b := fun _ _ => 0)
      (fun i => (hg i).add (continuous_const.mul (hk i))) (fun _ => continuous_const)
      (fun _ _ => le_rfl) fun i r hr => by rw [he i r hr]; ring
    have hk' (i) : Continuous fun r => (-1) * k i r := continuous_const.mul (hk i)
    rw [Mark.path_zero, Mark.path_add hg hk', Mark.path_const_mul _ hk] at h2
    linarith
  rw [openKernel, Mark.openKernel, vacuum_one]
  have h3 : Mark.openWeight J h j i 1 = path J k i 1 := rfl
  rw [h3, hz]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
