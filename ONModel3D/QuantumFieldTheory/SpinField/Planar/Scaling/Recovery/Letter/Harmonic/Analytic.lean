module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Rule

/-! All real-variable dependence of the finite mixture enters
through one sine of each input coordinate. The original table is
evaluated only at a fixed finite list of vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic

open UniqueCFT.Report (Law)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (R : (I → ℝ) → Law A) (n : ℕ) (t : ℝ)

def Through {E : Type} (w : I → ℝ) (f : (I → ℝ) → E) : Prop :=
  ∀ x y : I → ℝ, (∀ i, Real.sin (w i * x i) = Real.sin (w i * y i)) → f x = f y

theorem through : Through (fun _ => t) (rule R n t) := by
  intro x y h
  have he : bits t x = bits t y := by
    ext b
    simp only [bits,Law.array,Tag.Gain.coin,h]
  unfold rule trial
  rw [he]

theorem trial_analytic (y : Fin n → I → Bool) (x : I → ℝ) :
    AnalyticAt ℝ (fun u => (trial n t u).mass y) x := by
  simp only [trial,bits,Law.array,Tag.Gain.coin]
  refine Finset.analyticAt_fun_prod _ fun j _ => Finset.analyticAt_fun_prod _ fun i _ => ?_
  have hu : AnalyticAt ℝ (fun u : I → ℝ => u i) x :=
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt x
  have hs : AnalyticAt ℝ (fun u => Real.sin (t * u i)) x :=
    Real.analyticAt_sin.comp ((analyticAt_const (v := t)).mul hu)
  exact (analyticAt_const.add (analyticAt_const.mul
    (analyticAt_const.mul hs))).div analyticAt_const (by norm_num)

theorem analytic (a : A) (x : I → ℝ) :
    AnalyticAt ℝ (fun u => (rule R n t u).mass a) x := by
  simp only [rule,Law.bind_mass,Law.mean]
  exact Finset.analyticAt_fun_sum _ fun y _ => (trial_analytic n t y x).mul analyticAt_const

theorem continuous (a : A) : Continuous fun u => (rule R n t u).mass a :=
  continuous_iff_continuousAt.mpr fun x => (analytic R n t a x).continuousAt

theorem lower : ∃ b : ℝ, 0 < b ∧ ∀ u a, b ≤ (rule R n t u).mass a := by
  have : Nonempty A := (R 0).nonempty
  let M (k : (Fin n → I → Bool) × A) := (R (estimate t k.1)).mass k.2
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  exact ⟨M k,(R _).positive _,fun u a => (trial n t u).bind_lower _
    (fun y b => hk (y,b) (Finset.mem_univ _)) a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Harmonic
end
