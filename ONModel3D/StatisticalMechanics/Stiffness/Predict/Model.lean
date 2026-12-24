module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.PathLinear
import Mathlib.Tactic

/-! Spherical spins with prescribed amplitudes in arbitrary real fields and the
kernel of their marked open paths, continuity/real-wick.md, lines 1–27. One
visit of a path to a site integrates the amplitude of the site against its
radial density, which is part of the source of the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function FixedCenter.Large.Wick FixedCenter.Large.Radial LeeYang
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] {N : ℕ+}

/-- The interaction of vectors with couplings `J`, each unordered pair counted
twice with half its strength, in the fields `h`. -/
def action (J : V → V → ℝ) (h y : V → SpinSpace N) : ℝ :=
  (∑ x, ∑ z, J x z * ⟪y x, y z⟫_ℝ) / 2 + ∑ x, ⟪h x, y x⟫_ℝ

/-- The integral over the directions at given amplitudes. -/
def total (J : V → V → ℝ) (h : V → SpinSpace N) (f : (V → SpinSpace N) → ℝ) (r : V → ℝ) : ℝ :=
  ∫ σ, f (joined (r, σ)) * Real.exp (action J h (joined (r, σ))) ∂prior V N

/-- The radial density of all amplitudes. -/
def radius (N : ℕ+) (r : V → ℝ) : ℝ := ∏ x, radial N (r x)

/-- The integral over the directions with the radial density. -/
def shell (J : V → V → ℝ) (h : V → SpinSpace N) (f : (V → SpinSpace N) → ℝ) (r : V → ℝ) : ℝ :=
  radius N r * total J h f r

/-- The partition function with the radial density. -/
def vacuum (J : V → V → ℝ) (h : V → SpinSpace N) : (V → ℝ) → ℝ := shell J h fun _ => 1

variable {J : V → V → ℝ} {h : V → SpinSpace N} {f g : (V → SpinSpace N) → ℝ}

theorem continuous_action : Continuous (action J h) := by
  unfold action
  fun_prop

omit [Fintype V] in
theorem continuous_joined : Continuous (joined (V := V) (N := N)) :=
  continuous_pi fun x => (((continuous_apply x).comp continuous_fst).abs).smul
    (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd))

omit [Fintype V] in
theorem norm_joined (r : V → ℝ) (σ : V → Spin N) (x : V) : ‖joined (r, σ) x‖ = |r x| := by
  rw [joined, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_abs]

theorem continuous_total (hf : Continuous f) : Continuous (total J h f) := by
  have hc : Continuous fun p : (V → ℝ) × (V → Spin N) =>
      f (joined p) * Real.exp (action J h (joined p)) :=
    (hf.comp continuous_joined).mul (continuous_action.comp continuous_joined).rexp
  have := continuous_parametric_integral_of_continuous (μ := prior V N) (s := Set.univ)
    (f := fun r σ => f (joined (r, σ)) * Real.exp (action J h (joined (r, σ)))) hc isCompact_univ
  simp only [Measure.restrict_univ] at this
  exact this

theorem integrable_total (hf : Continuous f) (r : V → ℝ) : Integrable (fun σ =>
    f (joined (r, σ)) * Real.exp (action J h (joined (r, σ)))) (prior V N) := by
  have hc : Continuous fun σ : V → Spin N => joined (r, σ) :=
    continuous_joined.comp (continuous_const.prodMk continuous_id)
  exact ((hf.comp hc).mul (continuous_action.comp hc).rexp).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem radius_nonneg (r : V → ℝ) : 0 ≤ radius N r := Finset.prod_nonneg fun _ _ => radial_nonneg _

theorem continuous_radius : Continuous (radius (V := V) N) :=
  continuous_finsetProd _ fun x _ => continuous_radial.comp (continuous_apply x)

theorem radius_one : radius N (1 : V → ℝ) = 1 := by simp [radius, radial]

theorem continuous_shell (hf : Continuous f) : Continuous (shell J h f) :=
  continuous_radius.mul (continuous_total hf)

theorem continuous_vacuum : Continuous (vacuum J h) := continuous_shell continuous_const

theorem total_pos (r : V → ℝ) : 0 < total J h (fun _ => 1) r := by
  simp only [total, one_mul]
  have hc : Continuous fun σ : V → Spin N => joined (r, σ) :=
    continuous_joined.comp (continuous_const.prodMk continuous_id)
  exact LeeYang.partition_pos (continuous_action.comp hc)

theorem vacuum_nonneg (r : V → ℝ) : 0 ≤ vacuum J h r :=
  mul_nonneg (radius_nonneg r) (total_pos r).le

theorem vacuum_pos {r : V → ℝ} (hr : ∀ x, r x ≠ 0) : 0 < vacuum J h r :=
  mul_pos (Finset.prod_pos fun x _ => pow_pos (abs_pos.mpr (hr x)) _) (total_pos r)

theorem shell_abs (r : V → ℝ) : shell J h f (fun x => |r x|) = shell J h f r := by
  have h1 (σ : V → Spin N) : joined ((fun x => |r x|), σ) = joined (r, σ) := by
    funext x
    simp only [joined, abs_abs]
  simp only [shell, radius, radial, abs_abs, total, h1]

/-- A bound of the integrand passes to the shells. -/
theorem abs_shell_le (hf : Continuous f) {r : V → ℝ} {c : ℝ}
    (hc : ∀ σ : V → Spin N, |f (joined (r, σ))| ≤ c) : |shell J h f r| ≤ c * vacuum J h r := by
  have h1 : |total J h f r| ≤ c * total J h (fun _ => 1) r := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [total, ← integral_const_mul]
    refine integral_mono (integrable_total hf r).abs
      ((integrable_total continuous_const r).const_mul c) fun σ => ?_
    dsimp only
    rw [abs_mul, Real.abs_exp, one_mul]
    exact mul_le_mul_of_nonneg_right (hc σ) (Real.exp_pos _).le
  rw [vacuum, shell, shell, abs_mul, abs_of_nonneg (radius_nonneg r)]
  calc _ ≤ radius N r * (c * total J h (fun _ => 1) r) :=
        mul_le_mul_of_nonneg_left h1 (radius_nonneg r)
    _ = _ := by ring

variable [DecidableEq V]

/-- The weight of the marked open paths from `i` to `j`, with the partition
function of the weakened spins at their ends. -/
def openPath (J : V → V → ℝ) (h : V → SpinSpace N) (i j : V) : (V → ℝ) → ℝ :=
  path J (Mark.pin (vacuum J h) j) i

/-- The kernel `K°` of the marked open paths. -/
def openKernel (J : V → V → ℝ) (h : V → SpinSpace N) (i j : V) : ℝ :=
  openPath J h i j 1 / vacuum J h 1

theorem continuous_pin_vacuum (j i : V) : Continuous (Mark.pin (vacuum J h) j i) :=
  Mark.continuous_pin continuous_vacuum j i

theorem pin_vacuum_nonneg (j i : V) (r : V → ℝ) : 0 ≤ Mark.pin (vacuum J h) j i r := by
  unfold Mark.pin
  split_ifs
  exacts [vacuum_nonneg r, le_rfl]

theorem continuous_openPath (i j : V) : Continuous (openPath J h i j) :=
  continuous_path (continuous_pin_vacuum j) i

theorem openPath_nonneg (hJ : ∀ x y, 0 ≤ J x y) (i j : V) (r : V → ℝ) : 0 ≤ openPath J h i j r :=
  path_nonneg hJ (pin_vacuum_nonneg j) i r

theorem openKernel_nonneg (hJ : ∀ x y, 0 ≤ J x y) (i j : V) : 0 ≤ openKernel J h i j :=
  div_nonneg (openPath_nonneg hJ i j 1) (vacuum_nonneg 1)

theorem openKernel_symm (hJ : ∀ x y, J x y = J y x) (i j : V) :
    openKernel J h i j = openKernel J h j i := by
  rw [openKernel, openKernel, openPath, openPath, Mark.path_swap hJ continuous_vacuum]

/-- An even source gives even paths. -/
theorem path_abs {g : V → (V → ℝ) → ℝ} (hg : ∀ i (r : V → ℝ), g i (fun x => |r x|) = g i r) (i : V)
    (r : V → ℝ) : path J g i (fun x => |r x|) = path J g i r := by
  have h (n : ℕ) : ∀ (i : V) (r : V → ℝ), walk J g n i (fun x => |r x|) = walk J g n i r := by
    induction n with
    | zero => exact fun i r => sweep_abs (hg i) i r
    | succ n ih =>
      intro i r
      refine sweep_abs (f := fun r => ∑ x, J i x * walk J g n x r) (fun r => ?_) i r
      exact Finset.sum_congr rfl fun x _ => by rw [ih]
  exact tsum_congr fun n => h n i r

theorem openPath_abs (i j : V) (r : V → ℝ) :
    openPath J h i j (fun x => |r x|) = openPath J h i j r :=
  path_abs (fun i r => by simp only [Mark.pin, vacuum, shell_abs]) i r

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
