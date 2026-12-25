module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Step

/-! Bounded solutions of the first-step equation are sums of chains, and the
chains between any two pairs of sites commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type}

theorem Good.add {f h : (I → ℝ) → ℂ} (hf : Good f) (hh : Good h) : Good fun q => f q + h q := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨K, hK⟩ := hh.bound
  exact ⟨hf.measurable.add hh.measurable, M + K, fun q hq =>
    (norm_add_le _ _).trans (add_le_add (hM q hq) (hK q hq))⟩

theorem Good.smul {f : (I → ℝ) → ℂ} (hf : Good f) (c : ℂ) : Good fun q => c * f q := by
  obtain ⟨M, hM⟩ := hf.bound
  exact ⟨hf.measurable.const_mul c, ‖c‖ * M, fun q hq => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hM q hq) (norm_nonneg _))⟩

theorem Good.zero : Good fun _ : I → ℝ => (0 : ℂ) := ⟨measurable_const, 0, fun _ _ => by simp⟩

theorem Good.sum {ι : Type*} (s : Finset ι) {f : ι → (I → ℝ) → ℂ} (hf : ∀ i, Good (f i)) :
    Good fun q => ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)

theorem carry_congr (a b : I) {f h : (I → ℝ) → ℂ} (he : ∀ q, Inside q → f q = h q) (q : I → ℝ) :
    carry g a b f q = carry g a b h q :=
  integral_congr_ae ((trace_inside g a b q).mono fun r hr => he r hr.1)

theorem carry_add (a b : I) {f h : (I → ℝ) → ℂ} (hf : Good f) (hh : Good h) (q : I → ℝ) :
    carry g a b (fun r => f r + h r) q = carry g a b f q + carry g a b h q :=
  integral_add (hf.integrable g a b q) (hh.integrable g a b q)

omit [Fintype I] in
theorem carry_smul (a b : I) (c : ℂ) (f : (I → ℝ) → ℂ) (q : I → ℝ) :
    carry g a b (fun r => c * f r) q = c * carry g a b f q := integral_const_mul _ _

omit [Fintype I] in
theorem carry_zero (a b : I) (q : I → ℝ) : carry g a b (fun _ => 0) q = 0 := integral_zero _ _

theorem carry_sum {ι : Type*} (s : Finset ι) (a b : I) {f : ι → (I → ℝ) → ℂ}
    (hf : ∀ i, Good (f i)) (q : I → ℝ) :
    carry g a b (fun r => ∑ i ∈ s, f i r) q = ∑ i ∈ s, carry g a b (f i) q :=
  integral_finsetSum s fun i _ => (hf i).integrable g a b q

theorem norm_rest_le (a : I) {q : I → ℝ} (hq : Inside q) {f : (I → ℝ) → ℂ} (hf : Good f) {K : ℝ}
    (hK : ∀ r, Inside r → ‖f r‖ ≤ K * majorant g r) :
    ‖rest a f q‖ ≤ K * (majorant g q / speed g) := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK q hq)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hc : Continuous fun t : ℝ => K * majorant g (Function.update q a t) := by
    simp only [majorant_update]
    fun_prop
  rw [rest_eq a hq hf]
  refine (norm_integral_le_of_norm_le (g := fun t => K * majorant g (Function.update q a t))
    ((hc.intervalIntegrable 0 (q a)).1.mono_set Set.Ioo_subset_Ioc_self) ?_).trans ?_
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hK _ (hq.update a ht.1.le ht.2.le)
  · rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ q a from hq.1 a),
      intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_majorant g a q) hK0

/-- A bounded solution of the homogeneous equation vanishes. -/
theorem vanish {D : I → (I → ℝ) → ℂ} (hD : ∀ a, Good (D a))
    (he : ∀ a q, Inside q → D a q = ∑ c, (g.jump a c : ℂ) * rest a (D c) q)
    (a : I) {q : I → ℝ} (hq : Inside q) : D a q = 0 := by
  choose M hM using fun a => (hD a).bound
  let K := ∑ a, |M a|
  let θ := (speed g - 1) / speed g
  have hs := zero_lt_one.trans_le (speed_pos g)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (speed_pos g)) hs.le
  have hθ1 : θ < 1 := (div_lt_one hs).mpr (sub_lt_self _ one_pos)
  have hn (n : ℕ) : ∀ a q, Inside q → ‖D a q‖ ≤ K * θ ^ n * majorant g q := by
    induction n with
    | zero =>
      intro a q hq
      rw [pow_zero, mul_one]
      have h1 : ‖D a q‖ ≤ K := (hM a q hq).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
      exact h1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h1) (one_le_majorant g hq.1))
    | succ n ih =>
      intro a q hq
      rw [he a q hq]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun c => g.jump a c * (K * θ ^ n * (majorant g q / speed g))) fun c _ => ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (g.jump_nonneg a c)]
        exact mul_le_mul_of_nonneg_left (norm_rest_le g a hq (hD c) (ih c)) (g.jump_nonneg a c)
      · rw [← Finset.sum_mul]
        have hr : ∑ c, g.jump a c ≤ speed g - 1 := by linarith [row_le g a]
        have hp : 0 ≤ K * θ ^ n * (majorant g q / speed g) :=
          mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hθ0 n))
            (div_nonneg (Real.exp_pos _).le hs.le)
        refine (mul_le_mul_of_nonneg_right hr hp).trans (le_of_eq ?_)
        simp only [θ, pow_succ]
        ring
  have ht : Tendsto (fun n : ℕ => K * θ ^ n * majorant g q) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul K).mul_const (majorant g q)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht fun n => hn n a q hq)

theorem rest_add (a : I) {f h : (I → ℝ) → ℂ} (hf : Good f) (hh : Good h) (q : I → ℝ) :
    rest a (fun r => f r + h r) q = rest a f q + rest a h q := carry_add _ a a hf hh q

omit [Fintype I] in
theorem rest_smul (a : I) (c : ℂ) (f : (I → ℝ) → ℂ) (q : I → ℝ) :
    rest a (fun r => c * f r) q = c * rest a f q := carry_smul _ a a c f q

/-- The first-step equation determines its bounded solution. -/
theorem solve {F T : I → (I → ℝ) → ℂ} (hF : ∀ a, Good (F a)) (hT : ∀ a, Good (T a))
    (he : ∀ a q, Inside q → F a q = rest a (T a) q + ∑ c, (g.jump a c : ℂ) * rest a (F c) q)
    (a : I) {q : I → ℝ} (hq : Inside q) : F a q = ∑ b, carry g a b (T b) q := by
  let G (a : I) (q : I → ℝ) : ℂ := ∑ b, carry g a b (T b) q
  have hG (a : I) : Good (G a) := Good.sum _ fun b => (hT b).carry g a b
  have hgG (a : I) (q : I → ℝ) (hq : Inside q) :
      G a q = rest a (T a) q + ∑ c, (g.jump a c : ℂ) * rest a (G c) q := by
    simp only [G]
    rw [Finset.sum_congr rfl fun b _ => carry_step g a b hq (hT b), Finset.sum_add_distrib,
      Finset.sum_ite_eq Finset.univ a, ite_eq_left (Finset.mem_univ a), Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
    rw [← Finset.mul_sum, rest, carry_sum _ _ a a fun b => (hT b).carry g c b]
    rfl
  have hv := vanish g (D := fun a q => F a q + (-1) * G a q)
    (fun a => (hF a).add ((hG a).smul (-1))) (fun a q hq => ?_) a hq
  · linear_combination hv
  · rw [he a q hq, hgG a q hq]
    have hc (c : I) : (g.jump a c : ℂ) * rest a (fun q => F c q + (-1) * G c q) q =
        (g.jump a c : ℂ) * rest a (F c) q + (-1) * ((g.jump a c : ℂ) * rest a (G c) q) := by
      rw [rest_add a (hF c) ((hG c).smul (-1)), rest_smul]
      ring
    rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
