module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
import Mathlib.Tactic

/-! Local laws of fine quotients converge to the reference state when the
magnetization vanishes, uniform-phase-diagram/center/frequency.md, lines
143–147. Uniqueness of the stationary Gibbs state identifies every limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory Filter PhaseDiagram LeeYang
open scoped Topology

variable {N : ℕ+} {β : ℝ}

theorem mean_action {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T)
    (F : (T → Spin N) → ℝ) :
    mean (action β p) F = ∫ η, F η ∂(torusLaw N β p).toMeasure := by
  rw [integral_torusLaw]
  rfl

theorem mean_action_shift {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T)
    {F : (T → Spin N) → ℝ} (hF : Continuous F) (x : T) :
    mean (action β p) (fun η => F (torusShift x η)) = mean (action β p) F := by
  rw [mean_action, mean_action]
  exact (stationary_torusLaw N β p).integral_shift x hF

theorem fine_injOn (c : Covering) (S : Finset Site) :
    ∀ᶠ n in atTop, Set.InjOn (c.map n) (S : Set Site) := by
  classical
  let D := (S ×ˢ S).sup fun q => ∑ k, (q.1 k - q.2 k).natAbs
  filter_upwards [c.fine (D + 1) (Nat.succ_pos _)] with n hn
  intro x hx y hy he
  have h0 : c.map n (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact he
  funext k
  have h1 := hn _ h0 k
  have h2 : (x k - y k).natAbs ≤ D := by
    refine (Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans ?_
    exact Finset.le_sup (f := fun q : Site × Site => ∑ k, (q.1 k - q.2 k).natAbs)
      (Finset.mem_product.mpr ⟨hx, hy⟩ : (x, y) ∈ S ×ˢ S)
  have h3 : (x - y) k = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h1 ?_
    rw [Pi.sub_apply, Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_of_le h2
  rwa [Pi.sub_apply, sub_eq_zero] at h3

/-- Every continuous reading converges along a fine sequence of quotients. -/
theorem tendsto_mean (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (c : Covering)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Tendsto (fun n => mean (action β (c.map n)) (fun η => F (extendPeriod (c.map n) η))) atTop
      (𝓝 (∫ σ, F σ ∂(isotropicState N β).toMeasure)) := by
  have h := tendsto_torus_of_stationary_unique (N := N) (β := β) (ν := isotropicState N β)
    (l := atTop) (t := fun _ : ℕ => β) (p := c.map)
    (fun μ ht hg => stationary_eq_isotropic_of_zero hβ hz ht hg) tendsto_const_nhds (fine_injOn c)
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)
  refine hi.congr fun n => ?_
  rw [mean_action, torusState]
  exact integral_periodLaw (c.map n) _ hF

/-- The spins of the cube at a position are a translate of the periodic extension. -/
theorem chart_eq_extend {T : Type} [AddCommGroup T] (p : Site →+ T) (m : ℕ) (x : T)
    (η : T → Spin N) :
    η ∘ chart p m x = fun y : ↥(cube m) => extendPeriod p (torusShift x η) y.val := rfl

theorem continuous_window (m : ℕ) :
    Continuous fun (σ : SpinConfiguration N) (y : ↥(cube m)) => σ y.val :=
  continuous_pi fun y => continuous_apply y.val

/-- The mean of a cube function does not depend on the position. -/
theorem mean_chart {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T) (m : ℕ)
    {F : (↥(cube m) → Spin N) → ℝ} (hF : Continuous F) (x : T) :
    mean (action β p) (fun η => F (η ∘ chart p m x)) =
      mean (action β p) (fun η => F fun y => extendPeriod p η y.val) :=
  mean_action_shift p (F := fun η => F fun y => extendPeriod p η y.val)
    (hF.comp ((continuous_window m).comp (continuous_extendPeriod N p))) x

/-- The expectation of a cube function in the reference state. -/
def refer (N : ℕ+) (β : ℝ) (m : ℕ) (F : (↥(cube m) → Spin N) → ℝ) : ℝ :=
  ∫ σ, F (fun y => σ y.val) ∂(isotropicState N β).toMeasure

theorem tendsto_mean_cube (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (c : Covering)
    (m : ℕ) {F : (↥(cube m) → Spin N) → ℝ} (hF : Continuous F) :
    Tendsto (fun n => mean (action β (c.map n)) (fun η => F (η ∘ chart (c.map n) m 0))) atTop
      (𝓝 (refer N β m F)) := by
  simp only [mean_chart _ m hF]
  exact tendsto_mean hβ hz c (hF.comp (continuous_window m))

theorem mean_mul_left {I : Type} [Fintype I] (W F : (I → Spin N) → ℝ) (c : ℝ) :
    mean W (fun σ => c * F σ) = c * mean W F := by
  simp only [mean, mul_assoc, integral_const_mul, mul_div_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
