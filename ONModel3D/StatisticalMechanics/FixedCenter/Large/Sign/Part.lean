module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Visible
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The rotation of the hidden axis into a visible axis at one site. It gives an
identity between a function of the hidden coordinates and its integral
equation, uniform-phase-diagram/center/sign.md, (4), for one hidden axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open LayerBridge.Capacity (turn Changes variation)
open Projection (Poly ev visible rot mem_visible continuous_ev ev_add ev_sub ev_mul ev_sum ev_C ev_X
  ev_neg rot_visible rot_X_source rot_X_other rot_X_target changes_ev integral_rot_weight visible_X
  visible_pderiv)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V : Poly I N}
  {f g : (I → ℝ) → ℝ}

/-- The identity which trades the visible derivative at the site `i` for the
visible coordinate. The function `g` is half of the derivative of `f` in the
squared hidden coordinate. -/
def Flow (a : Fin N) (V : Poly I N) (i : I) (f g : (I → ℝ) → ℝ) : Prop :=
  ∀ k ≠ a, ∀ p ∈ visible I a a,
    reading a V f (pderiv (i, k) p + p * pderiv (i, k) V) = reading a V g (X (i, k) * p)

omit [Fintype I] in
theorem hidden_turn (i : I) (k : Fin N) (t z : ℝ) (σ : I → Spin N) :
    hidden a (turn a k (Pi.single i 1) z σ) =
      Function.update (hidden a (turn a k (Pi.single i 1) t σ)) i
        ((turn a k (Pi.single i 1) z σ i).val a) := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [hidden]
  · simp [hidden, hl, turn]

/-- A solution of the integral equation satisfies the rotation identity. -/
theorem flow_of_climb (hV : V ∈ visible I a a) (i : I) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x : I → ℝ, (∀ l, |x l| ≤ 1) →
      f x = x i * ∫ s in (0:ℝ)..x i, g (Function.update x i s)) : Flow a V i f g := by
  intro k hk p hp
  let Q (x : I → ℝ) : ℝ := ∫ s in (0:ℝ)..x i, g (Function.update x i s)
  have hc : Continuous Q := by
    have h1 : Continuous (Function.uncurry fun (x : I → ℝ) (s : ℝ) => g (Function.update x i s)) :=
      hg.comp (continuous_fst.update i continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h1
      (continuous_apply i)
  let r : I → ℝ := Pi.single i 1
  have hQ : Changes a k r (fun σ => Q (hidden a σ))
      (fun σ => -(σ i).val k * g (hidden a σ)) := by
    intro t σ
    let x := hidden a (turn a k r t σ)
    have e (z : ℝ) : Q (hidden a (turn a k r z σ)) =
        ∫ s in (0:ℝ)..(turn a k r z σ i).val a, g (Function.update x i s) := by
      rw [hidden_turn i k t z σ]
      simp only [Q, Function.update_self, Function.update_idem]
      rfl
    have h1 : HasDerivAt (fun z => (turn a k r z σ i).val a) (-(turn a k r t σ i).val k) t := by
      have := changes_ev (I := I) hk.symm r (X (i, a)) t σ
      simpa [rot_X_source hk.symm, r] using this
    have h2 : HasDerivAt (fun z => ∫ s in (0:ℝ)..z, g (Function.update x i s))
        (g (Function.update x i ((turn a k r t σ i).val a))) ((turn a k r t σ i).val a) :=
      ((hg.comp (continuous_const.update i continuous_id)).integral_hasStrictDerivAt _ _).hasDerivAt
    have h3 := h2.comp t h1
    have h4 : Function.update x i ((turn a k r t σ i).val a) = x := Function.update_eq_self i x
    rw [h4] at h3
    exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall e)).congr_deriv (mul_comm _ _)
  have hr (q : Poly I N) (hq : q ∈ visible I a a) (σ : I → Spin N) :
      ev (rot a k r q) σ = (σ i).val a * ev (pderiv (i, k) q) σ := by
    rw [rot_visible hk.symm i (hq i).1, ev_mul, ev_X]
  have hF : Changes a k r (fun σ => Q (hidden a σ) * ev p σ)
      (fun σ => -(σ i).val k * g (hidden a σ) * ev p σ +
        Q (hidden a σ) * ev (rot a k r p) σ) := fun t σ =>
    (hQ t σ).mul (changes_ev hk.symm r p t σ)
  have hx : Continuous fun σ : I → Spin N => (σ i).val k :=
    (continuous_ev (X (i, k))).congr fun σ => ev_X _ σ
  have c1 : Continuous fun σ : I → Spin N => Q (hidden a σ) := hc.comp continuous_hidden
  have c2 : Continuous fun σ : I → Spin N => g (hidden a σ) := hg.comp continuous_hidden
  have cp := continuous_ev (N := N) p
  have cV := (continuous_ev (N := N) V).rexp
  have cG : Continuous fun σ : I → Spin N => -(σ i).val k * g (hidden a σ) * ev p σ +
      Q (hidden a σ) * ev (rot a k r p) σ :=
    ((hx.neg.mul c2).mul cp).add (c1.mul (continuous_ev _))
  have hv := variation (continuous_ev V) (continuous_ev (rot a k r V)) (c1.mul cp) cG
    (changes_ev hk.symm r V) hF
  have hz := (LeeYang.partition_pos (continuous_ev (N := N) V)).ne'
  have i1 : Integrable (fun σ : I → Spin N => (-(σ i).val k * g (hidden a σ) * ev p σ +
      Q (hidden a σ) * ev (rot a k r p) σ) * Real.exp (ev V σ)) (prior I N) :=
    integrable_of_continuous (cG.mul cV)
  have i2 : Integrable (fun σ : I → Spin N => Q (hidden a σ) * ev p σ * ev (rot a k r V) σ *
      Real.exp (ev V σ)) (prior I N) :=
    integrable_of_continuous (((c1.mul cp).mul (continuous_ev _)).mul cV)
  rw [mean, mean, ← neg_div, div_left_inj₀ hz, ← sub_eq_zero, sub_neg_eq_add] at hv
  have hv := (integral_add i1 i2).trans hv
  rw [← sub_eq_zero, ← hv, reading, reading, ← integral_sub
    (integrable_reading V _ hf) (integrable_reading V _ hg)]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have hq : f (hidden a σ) = (σ i).val a * Q (hidden a σ) := h _ (abs_hidden_le σ)
  simp only [hr p hp, hr V hV, ev_add, ev_mul, ev_X, hq]
  ring

variable {A : I → I → ℝ} {c : I → ℝ}

omit [Fintype I] in
theorem rot_X_hidden (i j : I) {k : Fin N} (hk : k ≠ a) :
    rot a k (Pi.single i 1) (X (j, a) : Poly I N) = if j = i then -X (i, k) else 0 := by
  rw [rot_X_source hk.symm]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem rot_loadPoly (i : I) {k : Fin N} (hk : k ≠ a) :
    rot a k (Pi.single i 1) (loadPoly a c) = -(C (c i) * X (i, k)) := by
  simp only [loadPoly, map_sum, ← smul_eq_C_mul, Derivation.map_smul, rot_X_hidden i _ hk,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_neg]

theorem rot_hiddenPoly (hs : ∀ i j, A i j = A j i) (i : I) {k : Fin N} (hk : k ≠ a) :
    rot a k (Pi.single i 1) (hiddenPoly a A) = -(X (i, k) * loadPoly a (A i)) := by
  have h1 : rot a k (Pi.single i 1) (hiddenPoly a A) =
      ∑ l, ∑ m, (C (A l m / 2) * (if m = i then -(X (l, a) * X (i, k)) else 0) +
        C (A l m / 2) * (if l = i then -(X (m, a) * X (i, k)) else 0)) := by
    simp only [hiddenPoly, map_sum, ← smul_eq_C_mul, Derivation.map_smul, Derivation.leibniz,
      rot_X_hidden i _ hk, smul_eq_mul, mul_ite, mul_zero, mul_neg, smul_add]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have h2 : ∑ l, ∑ m, C (A l m / 2) * (if m = i then -(X (l, a) * X (i, k)) else (0 : Poly I N)) =
      -(X (i, k) * ∑ l, C (A i l / 2) * X (l, a)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hs l i]
    ring
  have h3 : ∑ l, ∑ m, C (A l m / 2) * (if l = i then -(X (m, a) * X (i, k)) else (0 : Poly I N)) =
      -(X (i, k) * ∑ l, C (A i l / 2) * X (l, a)) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h4 : loadPoly a (A i) = (∑ l, C (A i l / 2) * X (l, a) + ∑ l, C (A i l / 2) * X (l, a) :
      Poly I N) := by
    rw [loadPoly, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_mul, ← C_add, add_halves]
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [h2, h3, h4]
  ring

/-- The rotation identity for the averaged weighted pairs. -/
theorem flow_first (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a) (i : I) :
    Flow a V i (first A c i) fun x => ∑ m, A i m * first A c m x + c i * mass A x := by
  intro k hk p hp
  let S : Poly I N := hiddenPoly a A + V
  let F (y : I → ℝ) : ℝ := y i * (load c y * Real.exp (energy A y))
  let G (y : I → ℝ) : ℝ := load (A i) y * (load c y * Real.exp (energy A y)) +
    c i * Real.exp (energy A y)
  have cE := (continuous_energy A).rexp
  have cF : Continuous F := (continuous_apply i).mul ((continuous_load c).mul cE)
  have cG : Continuous G := ((continuous_load _).mul ((continuous_load c).mul cE)).add
    (continuous_const.mul cE)
  have e1 : first A c i = spread F := funext fun x => first_eq i x
  have e2 : (fun x => ∑ m, A i m * first A c m x + c i * mass A x) = spread G := by
    funext x
    have h1 : (fun y : I → ℝ => load (A i) y * (load c y * Real.exp (energy A y))) =
        fun y => ∑ m, A i m * (y m * (load c y * Real.exp (energy A y))) := funext fun y => by
      rw [load, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
    rw [spread_add, spread_const_mul, h1, spread_sum, mass]
    refine congrArg (· + _) (Finset.sum_congr rfl fun m _ => ?_)
    rw [spread_const_mul, first_eq]
  have v1 : pderiv (i, k) p + p * pderiv (i, k) V ∈ visible I a a :=
    add_mem (visible_pderiv hp _) (mul_mem hp (visible_pderiv hV _))
  rw [e1, e2, reading_spread hV v1 cF, reading_spread hV (mul_mem (visible_X hk hk i) hp) cG,
    ← sub_eq_zero, reading, reading, ← integral_sub (integrable_reading V _ cF)
      (integrable_reading V _ cG)]
  refine Eq.trans ?_ (integral_rot_weight (N := N) hk.symm (Pi.single i 1) S (loadPoly a c * p))
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [S, map_add, Derivation.leibniz, rot_visible hk.symm i (hp i).1,
    rot_visible hk.symm i (hV i).1, rot_loadPoly i hk, rot_hiddenPoly hs i hk, smul_eq_mul, ev_add,
    ev_mul, ev_neg, ev_X, ev_C, ev_loadPoly, ev_hiddenPoly, Real.exp_add, F, G]
  simp only [hidden]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
