module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row.Pick

/-! One further positive label, replica/coefficient.md. The logarithmic derivative of the
mass in the source of a nonnegative window decreases, and its squared decrease is at most
the decrease of the logarithmic curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row

open Polynomial Filter
open MeasureTheory (integral_congr_ae)
open scoped Topology ComplexConjugate
open StatisticalMechanics.LeeYang (prior partition signal causal)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product Graph.Source

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {P : Multiset (I → ℝ)} {W f p : I → ℝ}

/-- The source function with `n` factors of the window `W` and one further label `p`. -/
theorem source_poly (hij : i ≠ j) (n : ℕ) (L : List (I → ℝ)) (W f p : I → ℝ) (y t : ℂ) :
    source (exchange u v J) i (List.replicate n (-1 / (n : ℝ), ray i j (-1) W)) (rays i j L []) 0
        (ray i j 1 p) y (ray i j 1 f) t =
      partition (exchange (N := N) u v J) * (aeval t (poly u v J i j W f n L) +
        y * aeval t (poly u v J i j W f n (p ::ₘ L))) := by
  have hZ : (partition (exchange (N := N) u v J) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (LeeYang.partition_pos (continuous_exchange (u := u) (v := v) (J := J) N)).ne'
  have hc (P : Multiset (I → ℝ)) : Continuous fun σ : I → Spin N =>
      (-Complex.I) ^ P.card * labels i j P 0 σ *
        (1 + Complex.I / n * conj (value i j W σ)) ^ n *
          Complex.exp (t * (-Complex.I * value i j f σ)) :=
    ((continuous_const.mul (continuous_labels i j _ _)).mul ((continuous_const.add
      (continuous_const.mul (Complex.continuous_conj.comp (continuous_value i j W)))).pow n)).mul
        (continuous_const.mul (continuous_const.mul (continuous_value i j f))).cexp
  rw [← average_poly hij, ← average_poly hij, Source.average, Source.average, mul_div_assoc',
    ← add_div, mul_div_cancel₀ _ hZ, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (integrable_weighted (hc _))
      ((integrable_weighted (hc _)).const_mul y), source]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h0 : signal i (0 : LeeYang.Axis I N → ℝ) σ = 0 := by simp [LeeYang.signal_eq_sum]
  have hs : slopes i (List.replicate n (-1 / (n : ℝ), ray i j (-1) W)) σ =
      (1 + Complex.I / n * conj (value i j W σ)) ^ n := by
    rw [slopes, List.map_replicate, List.prod_replicate, signal_minus hij]
    congr 1
    push_cast
    ring
  have hl : labels i j (p ::ₘ (L : Multiset (I → ℝ))) 0 σ =
      value i j p σ * labels i j L 0 σ := by
    simp only [labels, Multiset.map_cons, Multiset.prod_cons, mul_assoc]
  simp only [Source.weight, h0, Complex.exp_zero, one_mul, hs, tags_rays hij, signal_plus hij, hl,
    Multiset.card_cons, Multiset.coe_card, List.length_nil, add_zero, Multiset.coe_nil, pow_succ]
  ring

theorem filled_zero (P : Multiset (I → ℝ)) :
    filled u v J i j W f P 0 = P.card.factorial * mass u v J i j W P := by
  have h : (P.card.factorial : ℝ) ≠ 0 := by exact_mod_cast P.card.factorial_ne_zero
  rw [mass, mul_div_cancel₀ _ h, filled, Multiset.replicate_zero, add_zero, add_zero]

/-- The two polynomials are a stable pair. -/
theorem poly_stable [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f) (hp : 0 ≤ p)
    (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass u v J i j W P) {n : ℕ} (hn : P.card ≤ n) (hn0 : 0 < n) :
    0 < (poly u v J i j W f n P).coeff 0 ∧
      Stable (poly u v J i j W f n P) (poly u v J i j W f n (p ::ₘ P)) ∧
        ∀ t : ℂ, 0 < t.im → aeval t (poly u v J i j W f n P) ≠ 0 := by
  have h0 : 0 < (poly u v J i j W f n P).coeff 0 := by
    have h1 : (0 : ℝ) < n.choose (P.card + 0) := by exact_mod_cast Nat.choose_pos hn
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 : (0 : ℝ) < P.card.factorial := by exact_mod_cast P.card.factorial_pos
    rw [coeff_poly, filled_zero]
    positivity
  have h1 : 0 ≤ (poly u v J i j W f n (p ::ₘ P)).coeff 0 :=
    coeff_nonneg hij hJ hW hf (Multiset.forall_mem_cons.mpr ⟨hp, hP⟩) n 0
  have hs (t y : ℂ) (ht : 0 < t.im) (hy : 0 < y.im ∨ y = 0) :
      aeval t (poly u v J i j W f n P) + y * aeval t (poly u v J i j W f n (p ::ₘ P)) ≠ 0 := by
    induction P using Quotient.inductionOn with | _ L
    have h := source_ne_zero (admits_exchange i u v hJ) (v := 0) (w := ray i j 1 p)
      (e := ray i j 1 f) (l := List.replicate n (-1 / (n : ℝ), ray i j (-1) W))
      (k := rays i j L []) (s := 0) rfl (ray_causal hij hp (by simp)) (ray_causal hij hf (by simp))
      (fun q hq => (List.eq_of_mem_replicate hq) ▸ ray_causal hij hW (by simp))
      (rays_causal hij hP (by simp)) hy (by
        rw [source_poly hij]
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (LeeYang.partition_pos
          (continuous_exchange (u := u) (v := v) (J := J) N)).ne') fun hz => ?_
        have he (q : ℝ[X]) : aeval (0 : ℂ) q = ((q.coeff 0 : ℝ) : ℂ) :=
          (coeff_zero_eq_aeval_zero' q).symm
        rw [he, he] at hz
        rcases hy with hy | rfl
        · have hi := congrArg Complex.im hz
          have hr := congrArg Complex.re hz
          simp only [Complex.add_im, Complex.add_re, Complex.im_mul_ofReal, Complex.re_mul_ofReal,
            Complex.ofReal_im, Complex.ofReal_re, zero_add, Complex.zero_im, Complex.zero_re]
            at hi hr
          rcases mul_eq_zero.mp hi with h | h
          · exact hy.ne' h
          · rw [show (poly u v J i j W f n (p ::ₘ (L : Multiset (I → ℝ)))).coeff 0 = 0 from h,
              mul_zero, add_zero] at hr
            exact h0.ne' hr
        · rw [zero_mul, add_zero] at hz
          exact h0.ne' (Complex.ofReal_eq_zero.mp hz)) ht
    rw [source_poly hij] at h
    exact right_ne_zero_of_mul h
  exact ⟨h0, fun t y ht hy => hs t y ht (Or.inl hy), fun t ht => by
    simpa using hs t 0 ht (Or.inr rfl)⟩

/-- The logarithmic derivative of the mass in the source of `f`. -/
def slope (u v : E → I) (J : E → ℝ) (i j : Fin N) (W f : I → ℝ) (P : Multiset (I → ℝ)) : ℝ :=
  mass u v J i j W (f ::ₘ P) / mass u v J i j W P

/-- The negative second logarithmic derivative of the mass in the source of `f`. -/
def bend (u v : E → I) (J : E → ℝ) (i j : Fin N) (W f : I → ℝ) (P : Multiset (I → ℝ)) : ℝ :=
  slope u v J i j W f P ^ 2 - mass u v J i j W (f ::ₘ f ::ₘ P) / mass u v J i j W P

/-- One further label. -/
theorem mass_step [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hp : 0 ≤ p) (hP : ∀ g ∈ P, 0 ≤ g) (hm : 0 < mass u v J i j W P) :
    mass u v J i j W P * mass u v J i j W (f ::ₘ p ::ₘ P) ≤
        mass u v J i j W (f ::ₘ P) * mass u v J i j W (p ::ₘ P) ∧
      (0 < mass u v J i j W (p ::ₘ P) →
        (slope u v J i j W f P - slope u v J i j W f (p ::ₘ P)) ^ 2 ≤
          bend u v J i j W f P - bend u v J i j W f (p ::ₘ P)) := by
  have hc (Q : Multiset (I → ℝ)) (m : ℕ) := tendsto_coeff (u := u) (v := v) (J := J) (i := i)
    (j := j) (W := W) (f := f) Q m
  have c0 (Q : Multiset (I → ℝ)) : Tendsto (fun n => (poly u v J i j W f n Q).coeff 0) atTop
      (𝓝 (mass u v J i j W Q)) := by simpa using hc Q 0
  have c1 (Q : Multiset (I → ℝ)) : Tendsto (fun n => (poly u v J i j W f n Q).coeff 1) atTop
      (𝓝 (mass u v J i j W (f ::ₘ Q))) := by
    have h := hc Q 1
    rwa [Multiset.replicate_one, add_comm, Multiset.singleton_add, Nat.factorial_one, Nat.cast_one,
      div_one] at h
  have c2 (Q : Multiset (I → ℝ)) : Tendsto (fun n => 2 * (poly u v J i j W f n Q).coeff 2) atTop
      (𝓝 (mass u v J i j W (f ::ₘ f ::ₘ Q))) := by
    have h := (hc Q 2).const_mul 2
    rw [show Q + Multiset.replicate 2 f = f ::ₘ f ::ₘ Q by
      rw [add_comm]; simp [Multiset.replicate_succ]] at h
    convert h using 2
    simp only [Nat.factorial_two, Nat.cast_ofNat]
    ring
  let M (n : ℕ) := poly u v J i j W f n P
  let K (n : ℕ) := poly u v J i j W f n (p ::ₘ P)
  have hs : ∀ᶠ n : ℕ in atTop, (M n).coeff 0 * (K n).coeff 1 ≤ (M n).coeff 1 * (K n).coeff 0 ∧
      (0 < (K n).coeff 0 → ((M n).coeff 1 / (M n).coeff 0 - (K n).coeff 1 / (K n).coeff 0) ^ 2 ≤
        (((M n).coeff 1 / (M n).coeff 0) ^ 2 - 2 * (M n).coeff 2 / (M n).coeff 0) -
          (((K n).coeff 1 / (K n).coeff 0) ^ 2 - 2 * (K n).coeff 2 / (K n).coeff 0)) := by
    filter_upwards [eventually_ge_atTop P.card, eventually_gt_atTop 0] with n hn hn0
    obtain ⟨h0, h1, h2⟩ := poly_stable hij hJ hW hf hp hP hm hn hn0
    exact h1.step h2 (coeff_nonneg hij hJ hW hf hP n) h0
      (coeff_nonneg hij hJ hW hf (Multiset.forall_mem_cons.mpr ⟨hp, hP⟩) n)
  refine ⟨le_of_tendsto_of_tendsto ((c0 P).mul (c1 (p ::ₘ P))) ((c1 P).mul (c0 (p ::ₘ P)))
    (hs.mono fun n h => h.1), fun hq => ?_⟩
  refine le_of_tendsto_of_tendsto
    ((((c1 P).div (c0 P) hm.ne').sub ((c1 (p ::ₘ P)).div (c0 (p ::ₘ P)) hq.ne')).pow 2)
    (((((c1 P).div (c0 P) hm.ne').pow 2).sub ((c2 P).div (c0 P) hm.ne')).sub
      ((((c1 (p ::ₘ P)).div (c0 (p ::ₘ P)) hq.ne').pow 2).sub
        ((c2 (p ::ₘ P)).div (c0 (p ::ₘ P)) hq.ne'))) ?_
  filter_upwards [hs, (c0 (p ::ₘ P)).eventually (lt_mem_nhds hq)] with n h h'
  exact h.2 h'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Row
end
