module

public import ONModel3D.StatisticalMechanics.Cylinder.Anchor.Flux
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Exchange
import Mathlib.Tactic

/-! Exchanging the two colours of the residual spins. Lifting all the
open chains to the full radii leaves both colours on equal footing,
even when sites or interaction edges occur repeatedly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness
open Mark (shellMean vectors)
open LeeYang (prior)
open Response (scale continuous_scale swapSpin swapSpin_apply)

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

variable {N : ℕ+} {a b : Fin N} {R : (V → SpinSpace N) → ℝ}

omit [DecidableEq V] in
theorem shell_sum {ι : Type} [Fintype ι] {F : ι → (V → SpinSpace N) → ℝ}
    (hF : ∀ i, Continuous (F i)) :
    shellMean (fun x => ∑ i, F i x) = fun r => ∑ i, shellMean (F i) r := by
  funext r
  have hc : Continuous (scale r (N := N)) :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have hi (i : ι) : Integrable (fun σ => F i (scale r σ)) (prior V N) :=
    Mark.integrable_prior ((hF i).comp hc)
  simp only [shellMean]
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]

omit [DecidableEq V] in
theorem shell_mul (u : ℝ) (F : (V → SpinSpace N) → ℝ) :
    shellMean (fun x => u * F x) = fun r => u * shellMean F r := by
  funext r
  rw [shellMean,integral_const_mul,shellMean,mul_left_comm]

theorem shell_chain (J : V → V → ℝ) (h : ℝ) (k : ℕ)
    (hN : 2 ≤ N.val) (hf : ContDiff ℝ 1 f) (hR : ContDiff ℝ 1 R) (hr : fixed a R) :
    shellMean (fun x => chain J h k f (pick a x) * R x) =
      chain J h k (shellMean (fun x => f (pick a x) * R x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc (i j : V) : Continuous fun x => track J i j (chain J h k f) (pick a x) * R x :=
      ((continuous_track J i j (continuous_chain k hf.continuous)).comp
        (smooth_pick a).continuous).mul hR.continuous
    have hu (i : V) : Continuous fun x => ∑ j, track J i j (chain J h k f) (pick a x) * R x :=
      continuous_finsetSum _ fun j _ => hc i j
    rw [chain,chain,← ih]
    simp only [mul_assoc,Finset.sum_mul,shell_mul,shell_sum hu,shell_sum (hc _),
      shell_track hN (smooth_chain k hf) hR hr]

def swapped (a b : Fin N) (R : (V → SpinSpace N) → ℝ) : Prop :=
  ∀ (r : V → ℝ) (σ : V → Spin N),
    R (scale r (fun i => swapSpin a b (σ i))) = R (scale r σ)

omit [Fintype V] [DecidableEq V] in
theorem pick_swap (r : V → ℝ) (σ : V → Spin N) (k : Fin N) :
    pick k (scale r (fun i => swapSpin a b (σ i))) =
      pick (Equiv.swap a b k) (scale r σ) := by
  funext i
  simp only [pick,scale,PiLp.smul_apply,swapSpin_apply]

omit [DecidableEq V] in
theorem shell_swap (hr : swapped a b R) (f g : (V → ℝ) → ℝ) :
    shellMean (fun x => f (pick a x) * (g (pick b x) * R x)) =
    shellMean (fun x => g (pick a x) * (f (pick b x) * R x)) := by
  funext r
  let S (σ : V → Spin N) : V → Spin N := fun i => swapSpin a b (σ i)
  have hm : MeasurePreserving S (prior V N) (prior V N) :=
    measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => swapSpin a b) (fun _ => PhaseDiagram.rotateSpin_measurePreserving _)
  have hS : MeasurableEmbedding S :=
    (Homeomorph.piCongrRight fun _ : V => swapSpin a b).measurableEmbedding
  unfold shellMean
  rw [← hm.integral_comp hS]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun σ => ?_))
  simp only [S,pick_swap,Equiv.swap_apply_left,Equiv.swap_apply_right,hr r σ,mul_left_comm]

theorem exchange (J : V → V → ℝ) (h : ℝ) (k : ℕ)
    (hN : 2 ≤ N.val) (hab : b ≠ a) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hR : ContDiff ℝ 1 R) (hr : fixed a R) (he : swapped a b R) :
    (∫ σ, chain J h k f (pick a (vectors σ)) * (g (pick b (vectors σ)) * R (vectors σ))
      ∂prior V N) =
    (∫ σ, chain J h k g (pick a (vectors σ)) * (f (pick b (vectors σ)) * R (vectors σ))
      ∂prior V N) := by
  have hu (u : (V → ℝ) → ℝ) : fixed a (fun x => u (pick b x) * R x) :=
    fun x i s => by simp only [pick_other hab,hr x i s]
  have h₁ := shell_chain J h k hN hf (((hg.comp (smooth_pick b)).mul hR)) (hu g)
  have h₂ := shell_chain J h k hN hg (((hf.comp (smooth_pick b)).mul hR)) (hu f)
  simp only [Function.comp_apply] at h₁ h₂
  rw [shell_swap he f g] at h₁
  have h₃ := congrFun (h₁.trans h₂.symm) 1
  rw [Mark.shellMean_one,Mark.shellMean_one] at h₃
  exact h₃

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end
