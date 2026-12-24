module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Hidden
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Drift

/-! Polynomials in the visible coordinates and the average over the hidden signs,
uniform-phase-diagram/center/sign.md, lines 64–78. Functions of the hidden
coordinates may be averaged against every visible reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible mem_visible continuous_ev hasDerivAt_eval ev_add ev_mul ev_sum ev_C
  ev_X)

variable {I : Type} [Fintype I] {N : ℕ+} {a : Fin N}

/-- The hidden coordinates of a configuration. -/
def hidden (a : Fin N) (σ : I → Spin N) (i : I) : ℝ := (σ i).val a

omit [Fintype I] in
theorem continuous_hidden : Continuous (hidden (I := I) a) :=
  continuous_pi fun i => (EuclideanSpace.proj a).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply i))

omit [Fintype I] in
theorem abs_hidden_le (σ : I → Spin N) (i : I) : |hidden a σ i| ≤ 1 :=
  (PiLp.norm_apply_le (σ i).val a).trans_eq (norm_eq_of_mem_sphere _)

omit [Fintype I] in
theorem hidden_flip (ε : I → ℤˣ) (σ : I → Spin N) :
    hidden a (flip a ε σ) = switch ε (hidden a σ) := funext fun i => flip_hidden ε σ i

/-- A visible polynomial does not see the hidden signs. -/
theorem blind_ev {p : Poly I N} (hp : p ∈ visible I a a) : Blind a (ev p) := by
  intro ε σ
  let τ := flip a ε σ
  let u (t : ℝ) (k : I × Fin N) := (σ k.1).val k.2 + t * ((τ k.1).val k.2 - (σ k.1).val k.2)
  have hd (t : ℝ) : HasDerivAt (fun r => eval (u r) p) 0 t := by
    have hk (k : I × Fin N) : HasDerivAt (fun r => u r k)
        ((τ k.1).val k.2 - (σ k.1).val k.2) t :=
      (((hasDerivAt_id' t).mul_const ((τ k.1).val k.2 - (σ k.1).val k.2)).const_add
        ((σ k.1).val k.2)).congr_deriv (one_mul _)
    refine (hasDerivAt_eval p hk).congr_deriv (Finset.sum_eq_zero fun k _ => ?_)
    obtain ⟨i, k⟩ := k
    by_cases ha : k = a
    · rw [ha, (hp i).1, map_zero, zero_mul]
    · rw [show (τ i).val k = (σ i).val k from flip_other ε σ i ha, sub_self, mul_zero]
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  have h1 : u 1 = fun k => (τ k.1).val k.2 := by
    funext k
    simp [u]
  have h0 : u 0 = fun k => (σ k.1).val k.2 := by
    funext k
    simp [u]
  rwa [h1, h0] at hc

/-- The quadratic hidden action. -/
def hiddenPoly (a : Fin N) (A : I → I → ℝ) : Poly I N :=
  ∑ i, ∑ j, C (A i j / 2) * (X (i, a) * X (j, a))

/-- The weighted sum of the hidden coordinates. -/
def loadPoly (a : Fin N) (c : I → ℝ) : Poly I N := ∑ k, C (c k) * X (k, a)

theorem ev_hiddenPoly (A : I → I → ℝ) (σ : I → Spin N) :
    ev (hiddenPoly a A) σ = energy A (hidden a σ) := by
  simp only [hiddenPoly, ev_sum, ev_mul, ev_C, ev_X, energy, Finset.sum_div, hidden]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ev_loadPoly (c : I → ℝ) (σ : I → Spin N) :
    ev (loadPoly a c) σ = load c (hidden a σ) := by
  simp only [loadPoly, ev_sum, ev_mul, ev_C, ev_X, load, hidden]

variable [DecidableEq I]

theorem average_hidden (F : (I → ℝ) → ℝ) (σ : I → Spin N) :
    average a (fun σ => F (hidden a σ)) σ = spread F (hidden a σ) := by
  simp only [average, spread, hidden_flip]

/-- Averaging the hidden signs against a reading without them. -/
theorem integral_spread {G : (I → Spin N) → ℝ} (hG : Blind a G) (hg : Continuous G)
    {F : (I → ℝ) → ℝ} (hF : Continuous F) :
    ∫ σ, G σ * spread F (hidden a σ) ∂prior I N = ∫ σ, G σ * F (hidden a σ) ∂prior I N := by
  rw [← integral_mul_average (a := a) (F := fun σ => F (hidden a σ)) hG hg
    (hF.comp continuous_hidden)]
  simp only [average_hidden]

variable {V p q : Poly I N} {f g : (I → ℝ) → ℝ}

omit [DecidableEq I] in
/-- The reading of a polynomial with a hidden factor and a visible weight. -/
def reading (a : Fin N) (V : Poly I N) (f : (I → ℝ) → ℝ) (p : Poly I N) : ℝ :=
  ∫ σ, ev p σ * f (hidden a σ) * Real.exp (ev V σ) ∂prior I N

omit [DecidableEq I] in
theorem integrable_reading (V p : Poly I N) (hf : Continuous f) :
    Integrable (fun σ => ev p σ * f (hidden a σ) * Real.exp (ev V σ)) (prior I N) :=
  integrable_of_continuous (((continuous_ev p).mul (hf.comp continuous_hidden)).mul
    (continuous_ev V).rexp)

omit [DecidableEq I] in
theorem reading_congr (h : ∀ σ, ev p σ * f (hidden a σ) = ev q σ * g (hidden a σ)) :
    reading a V f p = reading a V g q :=
  integral_congr_ae (ae_of_all _ fun σ => by simp only [h])

omit [DecidableEq I] in
theorem reading_add (hf : Continuous f) (p q : Poly I N) :
    reading a V f (p + q) = reading a V f p + reading a V f q := by
  rw [reading, reading, reading, ← integral_add (integrable_reading V p hf)
    (integrable_reading V q hf)]
  exact integral_congr_ae (ae_of_all _ fun σ => by simp only [ev_add, add_mul])

omit [DecidableEq I] in
theorem reading_const_mul (r : ℝ) (f : (I → ℝ) → ℝ) (p : Poly I N) :
    reading a V f (C r * p) = r * reading a V f p := by
  rw [reading, reading, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => by simp only [ev_mul, ev_C]; ring)

omit [DecidableEq I] in
theorem reading_sum {κ : Type*} (s : Finset κ) (hf : Continuous f) (p : κ → Poly I N) :
    reading a V f (∑ k ∈ s, p k) = ∑ k ∈ s, reading a V f (p k) := by
  simp only [reading]
  rw [← integral_finsetSum _ fun k _ => integrable_reading V (p k) hf]
  exact integral_congr_ae (ae_of_all _ fun σ => by simp only [ev_sum, Finset.sum_mul])

omit [DecidableEq I] in
theorem reading_add_left (hf : Continuous f) (hg : Continuous g) (p : Poly I N) :
    reading a V (fun x => f x + g x) p = reading a V f p + reading a V g p := by
  rw [reading, reading, reading, ← integral_add (integrable_reading V p hf)
    (integrable_reading V p hg)]
  exact integral_congr_ae (ae_of_all _ fun σ => by ring)

omit [DecidableEq I] in
theorem reading_const_mul_left (r : ℝ) (f : (I → ℝ) → ℝ) (p : Poly I N) :
    reading a V (fun x => r * f x) p = r * reading a V f p := by
  rw [reading, reading, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => by ring)

omit [DecidableEq I] in
theorem reading_sum_left {κ : Type*} (s : Finset κ) {f : κ → (I → ℝ) → ℝ}
    (hf : ∀ k, Continuous (f k)) (p : Poly I N) :
    reading a V (fun x => ∑ k ∈ s, f k x) p = ∑ k ∈ s, reading a V (f k) p := by
  simp only [reading]
  rw [← integral_finsetSum _ fun k _ => integrable_reading V p (hf k)]
  exact integral_congr_ae (ae_of_all _ fun σ => by simp only [Finset.mul_sum, Finset.sum_mul])

/-- A reading of a visible polynomial sees the average over the signs. -/
theorem reading_spread (hV : V ∈ visible I a a) (hp : p ∈ visible I a a) (hf : Continuous f) :
    reading a V (spread f) p = reading a V f p := by
  have hG : Blind a fun σ => ev p σ * Real.exp (ev V σ) := fun ε σ => by
    simp only [blind_ev hp ε σ, blind_ev hV ε σ]
  have h := integral_spread hG ((continuous_ev p).mul (continuous_ev V).rexp) hf
  rw [reading, reading]
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  · exact integral_congr_ae (ae_of_all _ fun σ => by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
