module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Step
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Iterate the displacements over every shorter cut before fixing the tested Taylor order. A fixed multiple of the logarithmic window pays for the geometric loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Finset Filter Asymptotics Meet Meet.Green Selection.Path Selection.Path.Series
open Selection.Path.Move
open Real (exp)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ} {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ} {s i : σ → ℕ}
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable [NormedSpace ℝ X] {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y} {d : ℕ → X}
    {y : σ → X} {t : σ → ℕ}

omit [NormedSpace ℝ X] in
theorem geometric {e : ℕ → X} {r : ℝ} (hr : 0 ≤ r) (h₀ : e 0 = 0) (n : ℕ)
    (h : ∀ j < n, ‖e (j+1)‖ ≤ 2*‖e j‖ + r) :
    ‖e n‖ ≤ (2:ℝ)^n * r := by
  have he : ‖e n‖ + r ≤ (2:ℝ)^n * r := by
    induction n with
    | zero => simp only [h₀,norm_zero,zero_add,pow_zero,one_mul,le_refl]
    | succ n ih =>
      have hi := ih fun j hj => h j (by omega)
      rw [pow_succ']
      linarith only [h n (Nat.lt_succ_self n),hi]
  exact (le_add_of_nonneg_right hr).trans he

theorem Span.cost (h : Span f l w b s i) (hw : PositiveScale l w) (N : ℕ) :
    (fun u => (2:ℝ)^i u * w (s u)^(b+2+N)) =O[f] fun u => w (s u)^N := by
  have ha := h.scale hw
  have hpay := ha.pay (C := ((b+2:ℕ):ℝ)) le_rfl N
    (isBigO_refl (fun u => (w ∘ s) u^(b+2+N)) f)
  refine (IsBigO.of_norm_eventuallyLE ?_).trans hpay
  filter_upwards [h.length hw,ha.pos] with u hu hp
  have hh : (2:ℝ)^i u ≤ exp (((b+2:ℕ):ℝ) * window (w ∘ s) u) := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    refine le_trans ?_ (Real.exp_le_exp.mpr hu)
    simpa only [← Real.exp_natCast_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith only [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) (i u)
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^i u)]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

open Selection.Path.Secant (derivative)

variable (hw : PositiveScale l w) (hJ : Depth.Common l w J) (hl : l ≤ atTop)
    (hu : Depth.Uniform l w 4) (hn : ∀ n, 0 ≤ w n)
    (hnext : (fun t => w (t+1)) =O[l] w)
    (hR : Meet.Trajectory.Growth l (fun n => layer (R n)))
    (h₀ : ∀ n, R n 0 = 0) (hf : Follows l w J R v)
    (hd : d =O[l] w) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n)
    (ht : Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0))
    (htr : Translates l w d v (fun t => v (t+1)))

include hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem iterate (h : Span f l w b s i) (hy : y =O[f] (w ∘ s)) (N : ℕ) :
    ∀ᶠ m in atTop, (fun u => error R d m (s u) (i u) (y u)) =O[f] fun u => w (s u)^N := by
  let j := fun z : σ × ℕ => min z.2 (i z.1 - 1)
  have hfst : Tendsto Prod.fst (f.curry (⊤ : Filter ℕ)) f := by
    intro Q hQ
    exact eventually_curry_iff.mpr ((show ∀ᶠ u in f, u ∈ Q from hQ).mono
      fun _ hu => Eventually.of_forall fun _ => hu)
  have h' : Span (f.curry ⊤) l w b (s ∘ Prod.fst) (fun z => j z+1) := by
    refine ⟨h.visit.comp hfst,?_⟩
    filter_upwards [hfst.eventually h.bound] with z hz
    unfold j
    rw [Function.comp_apply]
    omega
  have hh := step hw hJ hl hu hn hnext hR h₀ hf hd hv hbase ht htr h'
    (hy.comp_tendsto hfst) (b+2+N)
  filter_upwards [hh,eventually_ge_atTop 1] with m hm h₁
  refine (IsBigO.of_norm_eventuallyLE ?_).trans (h.cost hw N)
  filter_upwards [eventually_curry_iff.mp hm,h.visit.eventually hw.pos] with u hu hp
  apply geometric (e := fun n => error R d m (s u) n (y u)) (pow_nonneg hp.le _) (start R d h₁ (s u) (y u))
  intro k hk
  have he : j (u,k) = k := min_eq_left (show k ≤ i u - 1 by omega)
  have hh := eventually_top.mp hu k
  rw [he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
