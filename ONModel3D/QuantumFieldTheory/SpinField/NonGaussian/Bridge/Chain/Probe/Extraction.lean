module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Window

/-! Extract one full labelled chain against a transverse background. The terminal weight keeps the actual remaining radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

variable {Q : I → ℝ}

def Nonneg (Q : I → ℝ) (T : Table I) : Prop :=
  ∀ p n r, 0 ≤ r → r ≤ Q → 0 ≤ T p n r

theorem Nonneg.next (h : Nonneg Q T) (hw : 0 ≤ w) : Nonneg Q (tap w T) := by
  intro p n r hr hu
  rw [tap_apply,ContinuousMap.sum_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (add_nonneg (h _ _ _ hr hu) (h _ _ _ hr hu))

theorem Nonneg.power (h : Nonneg Q T) (hw : 0 ≤ w) (k : ℕ) : Nonneg Q ((tap w)^[k] T) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply'];exact ih.next hw

def observe (T : Table I) (q : I → ℝ) := ENNReal.ofReal (T 0 0 q)

omit [DecidableEq I] in
theorem observe_measurable (T : Table I) : Measurable (observe T) :=
  (T 0 0).continuous.measurable.ennreal_ofReal

theorem bare_end (g : Graph I E) (q : I → ℝ) (a b : I) {F : Reading I} (hf : Measurable F) :
    act (bare g a b) F q = ∫⁻ t, F (t 0) ∂Walk.paths g a b (initial q) := by
  rw [act,tsum_list,bare,zero_mul,zero_add,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Walk.paths_eval _ _ _ _ (f := fun t => F (t 0)) (hf.comp (measurable_pi_apply 0))]
    refine tsum_congr fun u => ?_
    by_cases he : finish a u = b
    · subst b
      rw [bare,ite_eq_left (by simp),ite_eq_left rfl,run_end g hf]
      rfl
    simp [bare,he]
  intro i _ hi
  simp [bare,hi]

theorem unroll (he : Equation g T) (ht : Nonneg Q T) (hw : 0 ≤ w)
    (hq : 0 ≤ q) (hu : q ≤ Q) (k : ℕ) (a : I) :
    ENNReal.ofReal (active a ((tap w)^[k+1] T) 0 0 q) =
      ∑ b, ENNReal.ofReal (2 * (k+1:ℕ) * w b) *
        act (bare g a b) (observe ((tap w)^[k] T)) q := by
  let U := (tap w)^[k+1] T
  let V := (tap w)^[k] T
  let B (b : I) := 2 * (↑(k+1):ℝ) * w b
  let H := fun b r => B b * V 0 0 r
  have hb (b : I) : 0 ≤ B b := mul_nonneg (by positivity) (hw b)
  have hc (b) : Continuous (H b) := continuous_const.mul (V 0 0).continuous
  have hh := Walk.integral_eq g (Q := Q) hc (F := fun i r => active i U 0 0 r)
    (fun i => (active i U 0 0).continuous) (fun i r hr hu =>
      mul_nonneg (hb _) (ht.power hw k 0 0 r hr hu)) (fun i r hr hu =>
      add_nonneg (ht.power hw (k+1) _ _ r hr hu) (ht.power hw (k+1) _ _ r hr hu))
    (by
      intro i r hr _
      have hh := driven he w (k+1) i 0 0 r hr
      change active i U 0 0 r = stay i r (close i U 0 0 + endTerm i w (k+1) T 0 0) + _ at hh
      rw [show close i U 0 0 = 0 by simp [close],zero_add] at hh
      exact hh) a (initial q) hq hu
  rw [show ENNReal.ofReal (active a U 0 0 q) = _ from hh.symm,← endpoint_sum g H hc]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bare_end g q a b (observe_measurable _),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun t => ENNReal.ofReal_mul (hb b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
