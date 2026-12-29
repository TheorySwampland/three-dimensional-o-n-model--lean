module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Jet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Positivity


/-! Reference profiles and their smooth test approximation on the entire real axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Squeeze

variable {b : ℝ} {g : ℝ → ℝ}

noncomputable def model (b : ℝ) (j : ℕ) (s : ℝ) : ℂ :=
  iteratedDeriv j (fun t => Complex.ofReal (Real.exp (-b * Real.exp t))) s

theorem model_zero (b s : ℝ) : model b 0 s = Complex.ofReal (Real.exp (-b * Real.exp s)) := by
  rw [model,iteratedDeriv_zero]

theorem model_deriv (b : ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (model b j) (model b (j+1) s) s := by
  have hf : ContDiff ℝ ∞ (fun t => Real.exp (-b * Real.exp t)) := by fun_prop
  have hd : ContDiff ℝ ∞ (fun t => Complex.ofReal (Real.exp (-b * Real.exp t))) :=
    Complex.ofRealCLM.contDiff.comp hf
  have hh := (contDiff_iff_iteratedDeriv.mp hd).2 j (by simp)
  unfold model
  rw [iteratedDeriv_succ]
  exact (hh s).hasDerivAt

private theorem jet_model_sub (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (q b : ℝ) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (fun t => transform g (Real.exp t) -
      Complex.ofReal (Real.exp (-b * Real.exp t))) s =
    jet q g 0 j 0 s - model b j s := by
  obtain ⟨δ,L,h⟩ := calibration q hg hc
  have hz : |(0:ℝ)| < δ := by rw [abs_zero]; exact h.width
  induction j generalizing s with
  | zero => rw [iteratedDeriv_zero,jet_zero,squeeze_zero,model_zero]
  | succ j ih =>
    have he : HasDerivAt (jet q g 0 j 0) (jet q g 0 (j+1) 0 s) s := by
      simpa only [zero_smul,one_smul,zero_add,Function.uncurry] using
        (h.joint 0 j hz s).path rfl (hasDerivAt_const s (0:ℝ)) (hasDerivAt_id' s)
    rw [iteratedDeriv_succ,← (he.fun_sub (model_deriv b j s)).deriv]
    exact congrArg (fun f : ℝ → ℂ => deriv f s) (funext ih)

theorem approximation (q : ℝ) (hb : 0 < b) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → ℝ, (∀ x, g (-x) = g x) ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ j : ℕ, j ≤ 2 → ∀ s : ℝ, ‖jet q g 0 j 0 s - model b j s‖ ≤ ε / (1+Real.exp s)^k := by
  obtain ⟨G,hG,hu⟩ := windows hb
  obtain ⟨n,hn⟩ := (hu k ε he).exists
  refine ⟨G n,(hG n).1,(hG n).2.1,(hG n).2.2,fun j hj s => ?_⟩
  rw [← jet_model_sub (hG n).2.1 (hG n).2.2]
  exact hn j hj s

theorem model_bound (hb : 0 < b) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ j : ℕ, j ≤ 2 → ∀ s : ℝ,
      ‖model b j s‖ ≤ C / (1+Real.exp s)^k := by
  obtain ⟨g,_,hg,hc,he⟩ := approximation 0 hb k zero_lt_one
  obtain ⟨δ,hd,C,hC,hh⟩ := jets 0 hg hc k
  refine ⟨C+1,by positivity,fun j hj s => ?_⟩
  rw [add_div]
  have hn : ‖model b j s‖ ≤ ‖jet 0 g 0 j 0 s‖ + ‖model b j s - jet 0 g 0 j 0 s‖ := by
    exact (show ‖model b j s‖ = ‖jet 0 g 0 j 0 s + (model b j s - jet 0 g 0 j 0 s)‖
      from by rw [add_comm,sub_add_cancel]).trans_le (norm_add_le ..)
  refine hn.trans
    (add_le_add (hh 0 j (by omega) 0 (by simpa only [abs_zero] using hd) s).2.1 ?_)
  rw [norm_sub_rev]
  exact he j hj s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
