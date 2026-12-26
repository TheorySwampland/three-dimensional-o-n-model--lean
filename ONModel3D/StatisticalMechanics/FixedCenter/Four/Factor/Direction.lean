module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Hyperbolic

/-! Two successive rows of directional derivatives. Approximation from the
interior of the cone allows both directions to have zero components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open LeeYang MvPolynomial Filter
open scoped Topology

variable {N : ℕ+} {I : Type*} [Fintype I] {b : Fin N} {x u v : Axis I N → ℝ}
  {P : MvPolynomial (Axis I N) ℝ} {d : ℕ}

def Test (x u v : Axis I N → ℝ) (P : MvPolynomial (Axis I N) ℝ) : Prop :=
  Row (eval x P) (eval x (dir u P)) (eval x (dir u (dir u P)))
    (eval x (dir v P)) (eval x (dir u (dir v P))) (eval x (dir u (dir u (dir v P))))

private theorem first_derivative (Q : MvPolynomial (Axis I N) ℝ) :
    (affineLineRestriction x u Q).coeff 1 = eval x (dir u Q) := by
  rw [← line_zero _ _ u, ← derivative_line, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative]
  simp

private theorem second_derivative (Q : MvPolynomial (Axis I N) ℝ) :
    2 * (affineLineRestriction x u Q).coeff 2 = eval x (dir u (dir u Q)) := by
  rw [← first_derivative, ← derivative_line, Polynomial.coeff_derivative]
  norm_num
  ring

theorem Regular.test (h : Regular b d P) (hu : u ∈ future I b) (hv : v ∈ future I b)
    (x : Axis I N → ℝ) : Test x u v P := by
  have he := row_of_resolves (h.resolves hu hv x) ((h.cone _ hu).2 x)
  simp only [Polynomial.coeff_zero_eq_eval_zero, line_zero, first_derivative, second_derivative] at he
  exact he

private theorem Test.limit {F : ℝ → MvPolynomial (Axis I N) ℝ}
    {a c : ℝ → Axis I N → ℝ} (hf : ∀ t, (F t).IsHomogeneous d)
    (hc : Continuous fun p : ℝ × (Axis I N → ℝ) => eval p.2 (F p.1))
    (ha : Continuous a) (hb : Continuous c)
    (h : ∀ t : ℝ, 0 < t → Test x (a t) (c t) (F t)) : Test x (a 0) (c 0) (F 0) := by
  have h₁ := continuous_dir hf hc ha
  have h₂ := continuous_dir (fun t => dir_homogeneous (a t) (hf t)) h₁ ha
  have h₃ := continuous_dir hf hc hb
  have h₄ := continuous_dir (fun t => dir_homogeneous (c t) (hf t)) h₃ ha
  have h₅ := continuous_dir (fun t => dir_homogeneous (a t) (dir_homogeneous (c t) (hf t))) h₄ ha
  have ht {f : ℝ × (Axis I N → ℝ) → ℝ} (hg : Continuous f) :
      Tendsto (fun t => f (t,x)) (𝓝[>] (0:ℝ)) (𝓝 (f (0,x))) :=
    ((hg.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact Row.limit (ht hc) (ht h₁) (ht h₂) (ht h₃) (ht h₄) (ht h₅)
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono h)

theorem Regular.tests (h : Regular b d P) (hd : 2 ≤ d) (hu : u ∈ causal I b)
    (hv : v ∈ causal I b) (x : Axis I N → ℝ) :
    Test x u v P ∧ Test x u v (LeeYang.dir v P) := by
  let e := beam (fun _ : I => 1) b
  have he : e ∈ future I b := future_beam _ fun _ => zero_lt_one
  let a (t : ℝ) := u + t • e
  let c (t : ℝ) := v + t • e
  have ha : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hp (t : ℝ) (ht : 0 < t) : a t ∈ future I b := causal_add_future hu (future_smul he ht)
  have hq (t : ℝ) (ht : 0 < t) : c t ∈ future I b := causal_add_future hv (future_smul he ht)
  have hF : Continuous (fun p : ℝ × (Axis I N → ℝ) => eval p.2 P) :=
    P.continuous_eval.comp continuous_snd
  have h₁ := Test.limit (F := fun _ => P) (fun _ => h.homogeneous) hF ha hc
    (fun t ht => h.test (hp t ht) (hq t ht) x)
  have h₂ := Test.limit (F := fun t => LeeYang.dir (c t) P)
    (fun t => dir_homogeneous _ h.homogeneous)
    (continuous_dir (F := fun _ => P) (fun _ => h.homogeneous) hF hc) ha hc
    (fun t ht => (h.dir hd (hq t ht)).test (hp t ht) (hq t ht) x)
  simpa only [a, c, zero_smul, add_zero] using And.intro h₁ h₂

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
