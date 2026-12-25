module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Cut.Axis
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Prediction
import Mathlib.Tactic

/-! The paths which avoid the observed set have at most the weight of all paths,
arrival/project.md (3). Two legs on an axis against a nonnegative reading of the observed
spins which does not see this axis dominate the kernel of the paths in the field of the
observed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Function FixedCenter.Large.Wick Stiffness Stiffness.Predict
open LeeYang (prior mean)
open Markov (spins rest off vectors)
open Cut (IsBlind shell_axis)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {S : Finset V}
  {F : (V → SpinSpace N) → ℝ} {e : SpinSpace N}

/-- The weight of the paths between two sites in the field of the observed spins. -/
def kernel (J : V → V → ℝ) (S : Finset V) (x y : V) (σ : V → Spin N) : ℝ :=
  openKernel (off J (S : Set V)) (rest J 0 S (vectors σ)) x y

theorem continuous_kernel (hJ0 : ∀ x y, 0 ≤ J x y) (S : Finset V) (x y : V) :
    Continuous (kernel (N := N) J S x y) :=
  (Markov.continuous_openKernel (Markov.off_nonneg hJ0 _) x y).comp
    ((Markov.continuous_rest J 0 S).comp Markov.continuous_vectors)

theorem kernel_dependsOn (S : Finset V) (x y : V) :
    DependsOn (kernel (N := N) J S x y) (S : Set V) := fun σ τ he => by
  have h1 : rest J 0 S (vectors σ) = rest J 0 S (vectors τ) := by
    funext z
    simp only [rest]
    split_ifs
    · rfl
    · exact congrArg _ (Finset.sum_congr rfl fun a ha => by
        rw [vectors, vectors, he a (Finset.mem_coe.mpr ha)])
  rw [kernel, kernel, h1]

/-- The paths which avoid a set weigh at most all paths. -/
theorem avoiding_le {g : V → (V → ℝ) → ℝ} (hg : ∀ i, Continuous (g i)) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hg0 : ∀ i r, 0 ≤ g i r) (S : Set V) (i : V) (r : V → ℝ) :
    Markov.avoiding J g S i r ≤ path J g i r := by
  rw [← Markov.avoiding_empty]
  exact hasSum_le (fun n => Markov.miss_anti hg hJ0 hg0 (Set.empty_subset S) n i r)
    (Markov.hasSum_miss hg S i r) (Markov.hasSum_miss hg ∅ i r)

omit [DecidableEq V] in
theorem shell_mean (F : (V → SpinSpace N) → ℝ) :
    shell J 0 F 1 = vacuum (N := N) J 0 1 * mean (spins J 0) fun σ => F (vectors σ) :=
  shell_one F

/-- The mean of a reading of the observed spins against the kernel in their field. -/
theorem mean_kernel (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (hF : Continuous F)
    (hFS : DependsOn F (S : Set V)) {x : V} (hx : x ∉ S) (y : V) :
    vacuum (N := N) J 0 1 * mean (spins J 0) (fun σ => F (vectors σ) * kernel J S x y σ) =
      path (off J (S : Set V)) (Mark.pin (shell J 0 F) y) x 1 := by
  rw [← integral_mul_openKernel hJ hF hFS hx y, ← integral_spins]
  have cv : Continuous fun σ : V → Spin N => F (vectors σ) := hF.comp Markov.continuous_vectors
  have dv : DependsOn (fun σ : V → Spin N => F (vectors σ)) (S : Set V) := fun σ τ he =>
    hFS fun z hz => by rw [vectors, vectors, he z hz]
  have ck := continuous_kernel (N := N) hJ0 S x y
  rw [← Markov.integral_moment J 0 S (cv.fun_mul ck)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have h1 : Markov.moment J 0 S (fun σ : V → Spin N => F (vectors σ) * kernel J S x y σ) ξ =
      F (vectors ξ) * kernel J S x y ξ * Markov.moment J 0 S (fun _ => 1) ξ := by
    have h2 := (Markov.moment_one_pos J 0 S ξ).ne'
    rw [← given_of_dependsOn (J := J) (h := 0) (S := S)
      (G := fun σ : V → Spin N => F (vectors σ) * kernel J S x y σ) (fun σ τ he => by
        exact congrArg₂ (· * ·) (dv he) (kernel_dependsOn S x y he)) ξ, given, div_mul_cancel₀ _ h2]
  dsimp only
  rw [h1, kernel]
  ring

/-- Two legs on an axis dominate the kernel, against every nonnegative reading of the
observed spins which does not see the axis. -/
theorem mean_kernel_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (he : ‖e‖ = 1)
    (hF : ContDiff ℝ 1 F) (hF0 : ∀ y, 0 ≤ F y) (hFS : DependsOn F (S : Set V)) (hb : IsBlind e F)
    {x : V} (hx : x ∉ S) (y : V) :
    mean (spins J 0) (fun σ : V → Spin N => F (vectors σ) * kernel J S x y σ) ≤
      mean (spins J 0) fun σ : V → Spin N => F (vectors σ) * (coord e x σ * coord e y σ) := by
  have hZ : 0 < vacuum (N := N) J 0 1 := vacuum_pos fun _ => one_ne_zero
  refine le_of_mul_le_mul_left ?_ hZ
  have cp (z : V) : Continuous (Mark.pin (shell J 0 F) y z) :=
    Mark.continuous_pin (continuous_shell hF.continuous) y z
  have hs (r : V → ℝ) : 0 ≤ shell J 0 F r := mul_nonneg (radius_nonneg r)
    (integral_nonneg fun σ => mul_nonneg (hF0 _) (Real.exp_pos _).le)
  have h1 := avoiding_le (J := J) (g := Mark.pin (shell J 0 F) y) cp hJ0 (fun z r => by
    unfold Mark.pin
    split_ifs
    exacts [hs r, le_rfl]) (S : Set V) x 1
  rw [Markov.avoiding, ite_eq_right (by simpa using hx), ← mean_kernel hJ hJ0 hF.continuous hFS hx y,
    ← shell_axis (h := 0) hJ he (fun _ => inner_zero_right _) hF hb x y 1, shell_mean] at h1
  refine h1.trans_eq (congrArg (vacuum J 0 1 * mean (spins J 0) ·) (funext fun σ => ?_))
  simp only [coord, vectors]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
