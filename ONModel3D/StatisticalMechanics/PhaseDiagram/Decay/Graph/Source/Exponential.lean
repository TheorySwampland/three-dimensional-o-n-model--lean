module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source.Form
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt.Source
public import ONModel3D.StatisticalMechanics.LeeYang.Zero

/-! The planar charge sources have no zero in the right half planes,
continuity/cone-source.md (3): the mean of `exp (∑ x a * z (f a) + ∑ y b * conj (z (g b)))`
is not zero when all real parts are positive and the windows are nonnegative. The windows
may vanish at some sites, so the strict cone theorem is used with a small common field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source

open Filter Metric
open scoped Topology ComplexConjugate
open StatisticalMechanics.LeeYang
open LayerBridge.Capacity (exchange continuous_exchange)
open Product
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (causal_add)

variable {I E A B : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype B] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {f : A → I → ℝ} {g : B → I → ℝ} {x : A → ℂ} {y : B → ℂ}

/-- The direction of a real combination of both signs. -/
def front (i j : Fin N) (f : A → I → ℝ) (g : B → I → ℝ) (α : A → ℝ) (β : B → ℝ) : Axis I N → ℝ :=
  ray i j 1 (combine α f) + ray i j (-1) (combine β g)

theorem signal_front (hij : i ≠ j) (α : A → ℝ) (β : B → ℝ) (σ : I → Spin N) :
    signal i (front i j f g α β) σ = -Complex.I * (inner i j f (fun a => (α a : ℂ)) σ +
      outer i j g (fun b => (β b : ℂ)) σ) := by
  rw [front, signal_add, signal_outer hij, signal_plus hij, value_combine, inner, mul_add]

omit [Fintype I] in
theorem front_causal (hij : i ≠ j) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) {α : A → ℝ} {β : B → ℝ}
    (hα : ∀ a, 0 ≤ α a) (hβ : ∀ b, 0 ≤ β b) : front i j f g α β ∈ causal I i :=
  causal_add (ray_causal hij (combine_nonneg hα hf) (by simp))
    (ray_causal hij (combine_nonneg hβ hg) (by simp))

omit [Fintype I] in
theorem front_line (α α' : A → ℝ) (β β' : B → ℝ) (q : ℝ) :
    front (N := N) i j f g α β + q • front i j f g α' β' =
      front i j f g (fun a => α a + q * α' a) (fun b => β b + q * β' b) := by
  have hc {C : Type} [Fintype C] (γ γ' : C → ℝ) (h : C → I → ℝ) (x : I) :
      combine (fun c => γ c + q * γ' c) h x = combine γ h x + q * combine γ' h x := by
    simp only [combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  funext p
  rcases p with _ | ⟨x, k⟩
  · simp [front, ray]
  · simp only [front, ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul, beam_some, hc]
    split_ifs <;> ring

/-- continuity/cone-source.md (3) on a finite ferromagnetic graph. -/
theorem exponential_ne_zero (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hf : ∀ a, 0 ≤ f a)
    (hg : ∀ b, 0 ≤ g b) (hx : ∀ a, 0 < (x a).re) (hy : ∀ b, 0 < (y b).re) :
    average u v J (fun σ => Complex.exp (inner i j f x σ + outer i j g y σ)) ≠ 0 := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hZ := (LeeYang.partition_pos hH).ne'
  rcases isEmpty_or_nonempty I with hI | hI
  · have h0 (σ : I → Spin N) : inner i j f x σ + outer i j g y σ = 0 := by
      simp [inner, outer, value]
    have h1 : average u v J (fun σ : I → Spin N => labels i j 0 0 σ) = 1 := by
      rw [average_labels hij]
      simp [table, labels, LayerBridge.Capacity.mean_const hH]
    simp only [h0, Complex.exp_zero]
    simpa [labels] using h1.trans_ne one_ne_zero
  let v₀ := front i j f g (fun a => -(x a).im) fun b => -(y b).im
  let e := front i j f g (fun a => (x a).re) fun b => (y b).re
  have he : e ∈ causal I i := front_causal hij hf hg (fun a => (hx a).le) fun b => (hy b).le
  have hadm := admits_exchange (N := N) i u v hJ
  let c := beam (fun _ : I => 1) i
  have hc : c ∈ future I i := future_beam i fun _ => one_pos
  let w (σ : I → Spin N) : ℂ := (Real.exp (exchange u v J σ) : ℂ)
  have hw : Continuous w := Complex.continuous_ofReal.comp (Real.continuous_exp.comp hH)
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ q : ℝ, dist q 0 < δ →
      (∀ a, 0 < (x a).re + q * -(x a).im) ∧ ∀ b, 0 < (y b).re + q * -(y b).im := by
    refine Metric.eventually_nhds_iff.mp ((eventually_all.mpr fun a => ?_).and
      (eventually_all.mpr fun b => ?_))
    · exact (show Continuous fun q : ℝ => (x a).re + q * -(x a).im by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using hx a))
    · exact (show Continuous fun q : ℝ => (y b).re + q * -(y b).im by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using hy b))
  let G (ε : ℝ) (r : ℂ) : ℂ := ∫ σ, Complex.exp (r * signal i v₀ σ) *
    (Complex.exp (Complex.I * (signal i e σ + ε * signal i c σ)) * w σ) ∂prior I N
  have c1 := continuous_signal i v₀
  have c2 := continuous_signal i e
  have c3 := continuous_signal i c
  have hG : Continuous fun p : ℝ × ℂ => G p.1 p.2 := by
    have h := continuous_parametric_integral_of_continuous (μ := prior I N)
      (f := fun (p : ℝ × ℂ) σ => Complex.exp (p.2 * signal i v₀ σ) *
        (Complex.exp (Complex.I * (signal i e σ + p.1 * signal i c σ)) * w σ))
      (by simp only [Function.uncurry_def]; fun_prop) isCompact_univ
    simpa only [MeasureTheory.Measure.restrict_univ] using h
  have h0 : G 0 0 ≠ 0 := by
    have h := source_ne_zero hadm (l := []) (k := []) (v := 0) (w := 0) (y := 0) (e := e) (s := 0)
      (t := Complex.I) rfl ⟨rfl, fun x => by simp⟩ he (by simp) (by simp) (Or.inr rfl) (by
        have hs : signal i (0 : Axis I N → ℝ) = fun _ => 0 := by
          funext σ
          simp [signal_eq_sum]
        have hp : (∫ σ : I → Spin N, w σ ∂prior I N) ≠ 0 := by
          rw [show (∫ σ : I → Spin N, w σ ∂prior I N) = ((partition (exchange u v J) : ℝ) : ℂ) from
            integral_ofReal]
          exact Complex.ofReal_ne_zero.mpr hZ
        simpa [source, weight, hs, slopes,
          QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.tags, w] using hp) (by simp)
    have hs : signal i (0 : Axis I N → ℝ) = fun _ => 0 := by
      funext σ
      simp [signal_eq_sum]
    simpa [source, weight, hs, slopes,
      QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.tags, w, G] using h
  have h1 : G 0 1 ≠ 0 := by
    refine limit_ne_zero (U := {r : ℂ | |r.im| < δ}) (F := fun n : ℕ => G (1 / ((n : ℝ) + 1)))
      (isOpen_lt Complex.continuous_im.abs continuous_const) (fun n => ?_)
      (fun ρ _ => uniform_zero hG tendsto_one_div_add_atTop_nhds_zero_nat ρ)
      (.of_forall fun n r hr => ?_) h0 (by simpa using hδ)
    · exact differentiable_integral c1 (by fun_prop)
    · have hq := hd r.im (by simpa [Real.dist_eq] using hr)
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := Nat.one_div_pos_of_nat
      have hv : (e + r.im • v₀) + ε • c ∈ future I i := by
        refine causal_add_future ?_ (future_smul hc hε)
        rw [front_line]
        exact front_causal hij hf hg (fun a => (hq.1 a).le) fun b => (hq.2 b).le
      have hv0 : v₀ none = 0 := by simp [v₀, front, ray]
      have h := hadm.ne_zero hv (u := r.re • v₀) (by simp [hv0])
      refine fun hz => h (Eq.trans (MeasureTheory.integral_congr_ae (.of_forall fun σ => ?_)) hz)
      simp only [w, signal_add, signal_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      nth_rw 3 [← Complex.re_add_im r]
      ring
  intro hz
  rw [average, div_eq_zero_iff] at hz
  refine h1 (Eq.trans (MeasureTheory.integral_congr_ae (.of_forall fun σ => ?_))
    (hz.resolve_right (Complex.ofReal_ne_zero.mpr hZ)))
  have hs (z : ℂ) : z = -Complex.I * ((-z.im : ℝ) : ℂ) + Complex.I * (-Complex.I * (z.re : ℂ)) := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    linear_combination (z.re : ℂ) * Complex.I_sq
  have h2 : inner i j f x σ + outer i j g y σ =
      signal i v₀ σ + Complex.I * signal i e σ := by
    rw [signal_front hij, signal_front hij]
    simp only [inner, outer, mul_add, Finset.mul_sum]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by conv_lhs => rw [hs (x a)]
                                               ring
    · exact Finset.sum_congr rfl fun b _ => by conv_lhs => rw [hs (y b)]
                                               ring
  dsimp only [w]
  rw [h2, Complex.exp_add]
  simp only [one_mul, Complex.ofReal_zero, zero_mul, add_zero, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Source
end
