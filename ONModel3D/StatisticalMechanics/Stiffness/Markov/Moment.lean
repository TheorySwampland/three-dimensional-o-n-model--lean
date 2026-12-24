module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Outer
import Mathlib.Tactic

/-! Readings with prescribed spins on a set. The marked paths, the weight of the
set and these readings depend continuously on the prescribed spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open MeasureTheory LeeYang LayerBridge.Capacity Filter
open Predict (openKernel)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {h : V → SpinSpace N} {A B U : Finset V}

theorem continuous_openKernel (hJ : ∀ x y, 0 ≤ J x y) (i j : V) :
    Continuous fun h : V → SpinSpace N => openKernel J h i j := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  have hs (s : ℝ) : Tendsto (fun h : V → SpinSpace N =>
      Real.exp (s * ∑ x, ‖h x - k x‖) * openKernel J k i j) (𝓝 k) (𝓝 (openKernel J k i j)) := by
    have hc : Continuous fun h : V → SpinSpace N =>
        Real.exp (s * ∑ x, ‖h x - k x‖) * openKernel J k i j := by fun_prop
    simpa using hc.tendsto k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hs (-2)) (hs 2) (fun h => ?_) fun h => ?_
  · have h₁ := openKernel_le hJ h (k - h) i j
    rw [add_sub_cancel] at h₁
    simp only [Pi.sub_apply,norm_sub_rev (k _)] at h₁
    dsimp only
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h₁
  · have h₁ := openKernel_le hJ k (h - k) i j
    rwa [add_sub_cancel] at h₁

omit [Fintype V] in
theorem continuous_rest (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) :
    Continuous (rest J h S) := by
  refine continuous_pi fun x => ?_
  unfold rest
  split_ifs <;> fun_prop

omit [DecidableEq V] in
theorem continuous_partition_spins (J : V → V → ℝ) :
    Continuous fun h : V → SpinSpace N => partition (spins J h) := by
  have hc : Continuous fun p : (V → SpinSpace N) × (V → Spin N) => Real.exp (spins J p.1 p.2) := by
    have hv : Continuous fun p : (V → SpinSpace N) × (V → Spin N) => vectors p.2 :=
      continuous_vectors.comp continuous_snd
    unfold spins Predict.action
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := prior V N) (s := Set.univ)
    (f := fun h σ => Real.exp (spins J h σ)) hc isCompact_univ
  rwa [Measure.restrict_univ] at h

theorem continuous_outer (J : V → V → ℝ) (h : V → SpinSpace N) (U : Finset V) :
    Continuous (outer J h U) := by
  have h₁ : Continuous (core J h U) := by
    unfold core
    fun_prop
  exact (h₁.comp continuous_vectors).add (((continuous_partition_spins _).comp
    ((continuous_rest J h U).comp continuous_vectors)).log fun σ =>
      (LeeYang.partition_pos (continuous_spins _ _)).ne')

theorem continuous_bridge (hJ0 : ∀ x y, 0 ≤ J x y) (h : V → SpinSpace N) (U A B : Finset V) :
    Continuous (bridge J h U A B) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => continuous_const.mul
    ((continuous_openKernel (off_nonneg hJ0 _) x y).comp
      ((continuous_rest J h U).comp continuous_vectors))

theorem bridge_congr {σ τ : V → Spin N} (he : ∀ x ∈ U, σ x = τ x) :
    bridge J h U A B σ = bridge J h U A B τ := by
  have h₁ : rest J h U (vectors σ) = rest J h U (vectors τ) := by
    funext x
    unfold rest
    split_ifs
    · rfl
    · exact congrArg (h x + ·) (Finset.sum_congr rfl fun z hz => by rw [vectors,vectors,he z hz])
  rw [bridge,bridge,h₁]

/-- The reading of `F` when the spins of `S` are prescribed. -/
def moment (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (F : (V → Spin N) → ℝ)
    (ξ : V → Spin N) : ℝ :=
  ∫ η, F (splice S η ξ) * Real.exp (spins J h (splice S η ξ)) ∂prior V N

theorem continuous_moment (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V)
    {F : (V → Spin N) → ℝ} (hF : Continuous F) : Continuous (moment J h S F) := by
  have hs : Continuous fun p : (V → Spin N) × (V → Spin N) => splice S p.2 p.1 :=
    (continuous_splice S).comp continuous_swap
  have h := continuous_parametric_integral_of_continuous (μ := prior V N) (s := Set.univ)
    (f := fun ξ η => F (splice S η ξ) * Real.exp (spins J h (splice S η ξ)))
    ((hF.comp hs).mul ((continuous_spins J h).comp hs).rexp) isCompact_univ
  rwa [Measure.restrict_univ] at h

theorem moment_one_pos (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V) (ξ : V → Spin N) :
    0 < moment J h S (fun _ => 1) ξ := by
  simp only [moment,one_mul]
  exact LeeYang.partition_pos ((continuous_spins J h).comp
    ((continuous_splice S).comp (continuous_id.prodMk continuous_const)))

theorem integral_moment (J : V → V → ℝ) (h : V → SpinSpace N) (S : Finset V)
    {F : (V → Spin N) → ℝ} (hF : Continuous F) :
    (∫ ξ, moment J h S F ξ ∂prior V N) = ∫ σ, F σ * Real.exp (spins J h σ) ∂prior V N :=
  (integral_splice S (hF.mul (continuous_spins J h).rexp)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
