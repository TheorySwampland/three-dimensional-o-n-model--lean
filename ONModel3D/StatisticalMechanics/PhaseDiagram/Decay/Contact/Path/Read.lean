module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Result

/-! The readings on one bridge and the correlations of the Gibbs law as values of
products of chains on the unit table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open Length (pole)
open LeeYang (prior)
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}

/-- The window restricted to its set of sites. -/
def within (S : Finset I) (f : I → ℝ) : I → ℝ := fun x => if x ∈ S then f x else 0

/-- The real direction of the field. -/
def along (i : Fin N) (t : ℝ) : Fin N → ℂ := Pi.single i ((t * √2 : ℝ) : ℂ)

theorem dot_along (i : Fin N) (t : ℝ) : dot (along i t) (along i t) / 4 = ((t ^ 2 / 2 : ℝ) : ℂ) := by
  have h : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  simp only [dot, along, Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun c _ hc => by simp [hc])]
  simp only [ite_true]
  push_cast
  linear_combination (t : ℂ) ^ 2 / 4 * h

theorem lin_along (S : Finset I) (f : I → ℝ) (i : Fin N) (t : ℝ) (ξ : Field I N) :
    lin (within S f) (along i t) ξ = ((t * √2 * ∑ x ∈ S, f x * ξ x i : ℝ) : ℂ) := by
  have h (x : I) : ∑ c, ((within S f x : ℝ) : ℂ) * along i t c * (ξ x c : ℂ) =
      if x ∈ S then ((t * √2 * (f x * ξ x i) : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun c _ hc => by simp [along, hc])]
    rw [within, along, Pi.single_eq_same]
    split_ifs
    · push_cast; ring
    · simp
  rw [lin, Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.mul_sum, Complex.ofReal_sum]

/-- The weight as a table. -/
theorem weight_field (hN : 2 ≤ N.val) (g : Bridge.Graph I E) (i : Fin N) (S : Finset I) (f : I → ℝ)
    (t : ℝ) {q : I → ℝ} (hq : Inside q) :
    (field g (within S f) (along i t) hN).val q = (weight g i S f t q : ℂ) := by
  rw [field, state, tab_apply _ hq, value, weight, Complex.ofReal_mul, ← integral_complex_ofReal]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  beta_reduce
  have ha : action g (spread' q σ) = exchange g.left g.right (g.weaken q) σ := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [spread', FixedCenter.Large.Response.scale, inner_smul_left, inner_smul_right,
      Bridge.Graph.weaken, conj_trivial]
    ring
  simp only [mono, pow_zero, one_mul]
  rw [lin_along, ha, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    mul_comm, ← Real.exp_add]
  rfl

omit [DecidableEq I] in
theorem weight_one_pos (g : Bridge.Graph I E) (i : Fin N) (S : Finset I) (f : I → ℝ) (t : ℝ) :
    0 < weight g i S f t 1 := Slot.weight_pos g i S f t fun _ => zero_lt_one

omit [Fintype I] [DecidableEq I] in
theorem inside_one : Inside (1 : I → ℝ) := ⟨zero_le_one, le_rfl⟩

/-- Every reading of the table left by one bridge in the field. -/
theorem bridge_mass (hN : 2 ≤ N.val) (g : Bridge.Graph I E) (i : Fin N) (S : Finset I) {f : I → ℝ}
    (hf : ∀ x, 0 ≤ f x) (t : ℝ) {ψ : (I → ℝ) → ℝ} (hψ : Measurable ψ) {K : ℝ}
    (hK : ∀ q, Inside q → |ψ q| ≤ K) (Ψ : Table I)
    (hΨ : ∀ q, Inside q → Ψ.val q = ψ q * (field g (within S f) (along i t) hN).val q) :
    ((∫ q, ψ q * ratio g i S f t q ∂bridge g i S f : ℝ) : ℂ) =
      mass Ψ (link g (within S f) (within S f)) / weight g i S f t 1 := by
  obtain ⟨M, hM, hr⟩ := Slot.exists_ratio_le g i S f t
  have h := (Slot.integral_bridge g i S f hN hf (φ := fun q => ψ q * ratio g i S f t q)
    (hψ.mul (Slot.measurable_ratio hN g i S f t)) (M := K * M) fun q hq => by
      rw [abs_mul, abs_of_nonneg (hr q hq).1]
      exact mul_le_mul (hK q hq) (hr q hq).2 (hr q hq).1 ((abs_nonneg _).trans (hK q hq))).2
  have hw0 := weight_one_pos g i S f 0
  have hwt := weight_one_pos g i S f t
  have hin (a b : I) : ∫ q, weight g i S f 0 q * (ψ q * ratio g i S f t q) ∂trace g a b 1 =
      weight g i S f 0 1 / weight g i S f t 1 * ∫ q, ψ q * weight g i S f t q ∂trace g a b 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((Slot.trace_pos g a b).mono fun q hq => ?_)
    have hq0 := (Slot.weight_pos g i S f 0 hq).ne'
    simp only [ratio]
    field_simp
  have hc (a b : I) : ((∫ q, ψ q * weight g i S f t q ∂trace g a b 1 : ℝ) : ℂ) =
      carry g a b Ψ.val 1 := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ((trace_inside g a b 1).mono fun q hq => ?_)
    beta_reduce
    rw [hΨ q hq.1, weight_field hN g i S f t hq.1, Complex.ofReal_mul]
  have hs (φ : I → ℂ) : ∑ x ∈ S, (f x : ℂ) * φ x = ∑ x, ((within S f x : ℝ) : ℂ) * φ x := by
    simp only [within, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change _ = ((link g (within S f) (within S f)).val Ψ).val 1 / _
  rw [h, link_apply]
  push_cast
  simp only [hin, Complex.ofReal_mul, Complex.ofReal_div, hc]
  have e1 : ∑ a ∈ S, ∑ b ∈ S, (f a : ℂ) * f b * ((weight g i S f 0 1 : ℂ) / weight g i S f t 1 *
      carry g a b Ψ.val 1) = (weight g i S f 0 1 : ℂ) / weight g i S f t 1 *
        ∑ a, ∑ b, ((within S f a : ℝ) : ℂ) * (within S f b : ℝ) * carry g a b Ψ.val 1 := by
    have e2 (a : I) : ∑ b, ((within S f a : ℝ) : ℂ) * (within S f b : ℝ) * carry g a b Ψ.val 1 =
        ((within S f a : ℝ) : ℂ) * ∑ b ∈ S, (f b : ℂ) * carry g a b Ψ.val 1 := by
      rw [hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [e2]
    rw [← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e1]
  have h1 : (weight g i S f 0 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  have h2 : (weight g i S f t 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwt.ne'
  field_simp

/-- The Gibbs law of the graph and the unnormalized means on the unit table. -/
theorem corr_value (u v : E → I) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (i : Fin N)
    (S : Finset I) (f : I → ℝ) (G : Field I N → ℂ) :
    ∫ σ, G (fun x => (σ x).val) ∂gibbs (N := N) (exchange u v J) =
      value (graph u v J hJ) G 1 / weight (graph u v J hJ) i S f 0 1 := by
  let g := graph u v J hJ
  let c : ℝ := ∑ e, if u e = v e then J e else 0
  have hE (σ : I → Spin N) : exchange u v J σ = action g (fun x => (σ x).val) + c := by
    simp only [exchange, action, c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    change _ = (if u e = v e then 0 else J e) * inner ℝ (σ (u e)).val (σ (v e)).val + _
    split_ifs with h
    · rw [h, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (σ (v e)).property]
      ring
    · ring
  have h1 (σ : I → Spin N) : spread' (1 : I → ℝ) σ = fun x => (σ x).val := by
    funext x
    simp [spread', FixedCenter.Large.Response.scale]
  have hj : jacobian N (1 : I → ℝ) = 1 := by simp [jacobian]
  have hw : (weight g i S f 0 1 : ℂ) = ((∫ σ : I → Spin N, Real.exp (action g fun x => (σ x).val)
      ∂prior I N : ℝ) : ℂ) := by
    rw [weight, hj, one_mul]
    congr 2
    funext σ
    rw [zero_mul, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Bridge.Graph.weaken]
  rw [gibbs, integral_tilted, value, hj, hw, Complex.ofReal_one, one_mul]
  simp only [h1, hE, Real.exp_add, integral_mul_const]
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  beta_reduce
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne', Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_exp]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
