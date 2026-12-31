module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Strip
import Mathlib.Tactic.FunProp

/-! Taking limits in strip identities requires a common exponential
bound only on the two boundary orbits. The bound in the interior
of each approximating strip may diverge. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Complex Filter MeasureTheory
open scoped Topology Real

variable {f g a b : ℝ → ℂ} {u v : ℕ → ℝ → ℂ} {n : ℕ} {h : ℝ}

structure Approximation (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ) : Prop where
  tests : ∀ j, Continuous (u j)
  cont : Continuous f
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j t, ‖u j t‖ ≤ Real.exp (B*(1+|t|))
  converges : ∀ t, Tendsto (fun j => u j t) atTop (𝓝 (f t))

theorem Approximation.moderate (hf : Approximation u f) : Moderate f := by
  obtain ⟨B,hp,hB⟩ := hf.bound
  exact ⟨hf.cont,B,hp,fun t => le_of_tendsto (hf.converges t).norm (.of_forall fun j => hB j t)⟩

theorem Approximation.smeared (hf : Approximation u f) (hn : 0 < n) (z : ℂ) :
    Tendsto (fun j => test (u j) n z) atTop (𝓝 (test f n z)) := by
  obtain ⟨B,hp,hB⟩ := hf.bound
  let C := Real.exp (2*‖n*z‖^2+B+B^2)
  simp only [test_eq _ hn]
  refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (-(1/4)*x^2)*C) ?_
    ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).mul_const C) ?_ ?_
  · intro j
    have hc := hf.tests j
    apply Continuous.aestronglyMeasurable
    unfold kernel
    fun_prop
  · exact fun j => .of_forall fun x => dominate hp (hB j) hn x le_rfl
  exact .of_forall fun x => (hf.converges _).const_mul _

theorem Approximation.shift (hf : Approximation u f) (hg : Approximation v g)
    (hs : ∀ j, ∃ F, Trace F h (u j) (v j)) (hn : 0 < n) (z : ℂ) :
    test g n z = test f n (z+h*I) := by
  refine tendsto_nhds_unique (hg.smeared hn z) ((hf.smeared hn _).congr fun j => ?_)
  obtain ⟨_,ht⟩ := hs j
  exact (ht.shift hn z).symm

theorem realRow {w u' w' : ℕ → ℝ → ℂ}
    (hg : Approximation u g) (ha : Approximation v a) (hb : Approximation w b)
    (hg' : Approximation u' g) (hb' : Approximation w' b)
    (hq : ∀ j, ∃ F, Trace F (π/2) (u j) (v j))
    (hu : ∀ j, ∃ F, Trace F π (u j) (w j))
    (hw : ∀ j, ∃ F, Trace F π (w' j) (u' j)) : RealRow g a := by
  refine ⟨hg.moderate,ha.moderate,fun _ hn => hg.moderate.entire hn,?_,?_⟩
  · intro n hn z
    simpa only [ofReal_div,ofReal_ofNat] using hg.shift ha hq hn z
  intro n hn z
  have he := hb'.shift hg' hw hn (z-π*I)
  rw [sub_add_cancel] at he
  exact (hg.shift hb hu hn z).symm.trans he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
