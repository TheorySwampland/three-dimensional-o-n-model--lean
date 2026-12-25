module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Cone
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The mean over translates keeps a fixed part of the norm after some steps along the normal,
plateau/spread.md (2). Transversally the weights are geometric. Their sum is inverted by one
transverse difference, which the cone bounds. Along the normal the mean is uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory Finset
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {k : ℤ}
  {F G : SpinConfiguration N → ℝ} {u u' : Site} {m r : ℕ} {K : ℝ}

/-- The ratio of the transverse weights. -/
def ratio (m : ℕ) : ℝ := 1 - 1 / m

/-- The sum of the transverse weights. -/
def mass (m : ℕ) : ℝ := ∑ j ∈ range m, ratio m ^ j

theorem ratio_nonneg (hm : 1 ≤ m) : 0 ≤ ratio m := by
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [ratio, sub_nonneg, div_le_one (by linarith)]
  exact this

theorem ratio_le : ratio m ≤ 1 := sub_le_self _ (by positivity)

theorem ratio_pow (hm : 1 ≤ m) : ratio m ^ m ≤ 1 / 2 := by
  have h := Real.one_sub_div_pow_le_exp_neg (n := m) (t := 1) (by exact_mod_cast hm)
  exact h.trans (by linarith [Real.exp_neg_one_lt_d9])

theorem mass_le (hm : 1 ≤ m) : mass m ≤ m := by
  refine (sum_le_card_nsmul _ _ 1 fun j _ => pow_le_one₀ (ratio_nonneg hm) ratio_le).trans ?_
  simp

theorem le_mass (hm : 1 ≤ m) : (m:ℝ) / 2 ≤ mass m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h := mul_neg_geom_sum (ratio m) m
  have h1 : 1 - ratio m = 1 / m := by rw [ratio, sub_sub_cancel]
  rw [h1, one_div_mul_eq_div, div_eq_iff hm0.ne'] at h
  have h2 := ratio_pow hm
  rw [mass, h]
  nlinarith

/-- The mean with geometric weights over `m` steps in one direction. -/
def fade (m : ℕ) (u : Site) : Shifts := (mass m)⁻¹ • ∑ j ∈ range m, ratio m ^ j • tau u ^ j

/-- The uniform mean over `m` steps in one direction. -/
def even (m : ℕ) (u : Site) : Shifts := (m : ℝ)⁻¹ • ∑ j ∈ range m, tau u ^ j

theorem fade_bound (hr : IsReflectionPositiveState ν.toMeasure) (hu : n.ht u = 0) (hK : 0 ≤ K)
    (hb : IsBound ν n ((tau u - 1) * tau n.v ^ m) (K / (m + 1))) (hm : 1 ≤ m)
    (h : Above n k F) :
    size ν n k (act (tau n.v ^ m) F) ≤ 2 * (1 + K) * size ν n k (act (fade m u) F) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hq := ratio_nonneg hm
  have hM : 0 < mass m := (half_pos hm0).trans_le (le_mass hm)
  set q := ratio m with hqd
  set S : Shifts := ∑ j ∈ range m, (q • tau u) ^ j with hS
  have hSe : S = mass m • fade m u := by
    rw [fade, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
    exact sum_congr rfl fun j _ => smul_pow _ _ _
  have hu1 : IsBound ν n (tau u) 1 := .tau hr hu.ge
  have hA := (tau_bound hr n).pow zero_le_one m
  have hf : IsBound ν n (fade m u) (|(mass m)⁻¹| * ∑ j ∈ range m, |q ^ j| * 1 ^ j) :=
    (IsBound.sum hr _ fun j _ => (hu1.pow zero_le_one j).smul hr _).smul hr _
  have hV : IsBound ν n ((q • tau u) ^ m) (1 / 2) := by
    have h1 := (hu1.smul hr q).pow (by positivity) m
    rw [mul_one, abs_of_nonneg hq] at h1
    exact h1.mono (ratio_pow hm)
  have hD : IsBound ν n ((1 - q • tau u) * tau n.v ^ m) ((1 + K) / m) := by
    have h1 := (hA.smul hr (1 - q)).sub hr (hb.smul hr q)
    have e : (1 - q) • tau n.v ^ m - q • ((tau u - 1) * tau n.v ^ m) =
        (1 - q • tau u) * tau n.v ^ m := by
      simp only [sub_mul, smul_sub, sub_smul, one_smul, one_mul, smul_mul_assoc]
      abel
    rw [e] at h1
    refine h1.mono ?_
    have h2 : 1 - q = 1 / m := by rw [hqd, ratio, sub_sub_cancel]
    rw [h2, abs_of_pos (by positivity), abs_of_nonneg hq, one_pow, mul_one, add_div]
    refine add_le_add le_rfl ?_
    calc q * (K / (m + 1)) ≤ 1 * (K / m) := mul_le_mul ratio_le
          (div_le_div_of_nonneg_left hK hm0 (by linarith)) (by positivity) zero_le_one
      _ = K / m := one_mul _
  have hH := hA.above h
  set H := act (tau n.v ^ m) F with hHd
  have e1 : H = act ((1 - q • tau u) * tau n.v ^ m) (act S F) + act ((q • tau u) ^ m) H := by
    rw [← act_mul, hHd, ← act_mul, ← LinearMap.add_apply, ← map_add]
    congr 2
    have := mul_neg_geom_sum (q • tau u) m
    rw [← hS] at this
    calc tau n.v ^ m = (1 - (q • tau u) ^ m) * tau n.v ^ m + (q • tau u) ^ m * tau n.v ^ m := by ring
      _ = _ := by
        rw [← this]
        ring
  have hSF : Above n k (act S F) := by
    rw [hSe, map_smul, LinearMap.smul_apply]
    exact (hf.above h).smul _
  have h2 : size ν n k (act S F) ≤ m * size ν n k (act (fade m u) F) := by
    rw [hSe, map_smul, LinearMap.smul_apply, size_smul (hf.above h).continuous _ hr, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_right (mass_le hm) size_nonneg
  have h3 : size ν n k H ≤ (1 + K) / m * (m * size ν n k (act (fade m u) F)) +
      1 / 2 * size ν n k H := by
    conv_lhs => rw [e1]
    refine (size_add_le hr (hD.above hSF) (hV.above hH)).trans (add_le_add ?_ (hV.bound hH))
    exact (hD.bound hSF).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (1 + K) / m * (m * size ν n k (act (fade m u) F)) =
      (1 + K) * size ν n k (act (fade m u) F) := by
    field_simp
  rw [h4] at h3
  linarith

theorem form_act_sum (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F)
    (hG : Continuous G) (s : Finset ℕ) (f : ℕ → Shifts) :
    form ν n k F (act (∑ j ∈ s, f j) G) = ∑ j ∈ s, form ν n k F (act (f j) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih, map_add, LinearMap.add_apply,
      form_comm hr hF ((continuous_act _ hG).add (continuous_act _ hG)),
      form_add_left (continuous_act _ hG) (continuous_act _ hG) hF,
      form_comm hr (continuous_act _ hG) hF, form_comm hr (continuous_act _ hG) hF]

theorem even_above (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n k F) :
    Above n k (act (even m n.v) F) :=
  ((IsBound.sum hr (range m) fun j _ => (tau_bound hr n).pow zero_le_one j).smul hr
    (m:ℝ)⁻¹).above h

theorem even_bound (hr : IsReflectionPositiveState ν.toMeasure) (hm : 1 ≤ m) (h : Above n k F) :
    size ν n k (act (tau n.v ^ m) F) ≤ size ν n k (act (even m n.v) F) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hF := h.continuous
  have hA := (tau_bound hr n).pow zero_le_one m
  have hH := hA.above h
  have aA := (adjoint_normal hr n).pow m
  have hval (j : ℕ) : form ν n k (act (tau n.v ^ m) F) (act (tau n.v ^ j) F) =
      form ν n (k - (m + j : ℕ)) F F := by
    rw [aA hF (continuous_act _ hF), ← act_mul, ← pow_add, form_pow]
  have h1 : size ν n k (act (tau n.v ^ m) F) ^ 2 ≤
      form ν n k (act (tau n.v ^ m) F) (act (even m n.v) F) := by
    rw [size_sq hr hH, hval, even, map_smul, LinearMap.smul_apply,
      form_comm hr hH.continuous ((continuous_act _ hF).const_smul _), form_smul_left,
      form_comm hr (continuous_act _ hF) hH.continuous, form_act_sum hr hH.continuous hF,
      inv_mul_eq_div, le_div_iff₀ hm0]
    calc _ = ∑ _j ∈ range m, form ν n (k - (m + m : ℕ)) F F := by
          rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun j hj => by
          rw [hval]
          have := mem_range.mp hj
          exact form_mono hr (h.mono (by omega)) (by omega)
  have h2 := h1.trans ((le_abs_self _).trans (form_le hr hH (even_above hr h)))
  rcases (size_nonneg (ν := ν) (n := n) (k := k) (F := act (tau n.v ^ m) F)).eq_or_lt with h3 | h3
  · rw [← h3]
    exact size_nonneg
  · exact le_of_mul_le_mul_left (by rwa [← sq]) h3

/-- The mean in all three directions. -/
theorem average (hr : IsReflectionPositiveState ν.toMeasure) (hu : n.ht u = 0) (hu' : n.ht u' = 0)
    (hK : 0 ≤ K) (hb : IsBound ν n ((tau u - 1) * tau n.v ^ m) (K / (m + 1)))
    (hb' : IsBound ν n ((tau u' - 1) * tau n.v ^ m) (K / (m + 1))) (hm : 1 ≤ m) (h3 : 3 * m ≤ r)
    (h : Above n k F) :
    size ν n k (act (tau n.v ^ r) F) ≤
      (2 * (1 + K)) ^ 2 * size ν n k (act (even m n.v * fade m u * fade m u') F) := by
  have hf {u : Site} (hu : n.ht u = 0) {F} (h : Above n k F) : Above n k (act (fade m u) F) :=
    ((IsBound.sum hr (range m) fun j _ => ((IsBound.tau (ν := ν) hr hu.ge).pow zero_le_one j).smul hr
      (ratio m ^ j)).smul hr (mass m)⁻¹).above h
  have hA (i : ℕ) := (tau_bound hr n).pow zero_le_one i
  have hc : 0 ≤ 2 * (1 + K) := by positivity
  have h1 := (hA (r - 3 * m)).bound ((hA (3 * m)).above h)
  rw [← act_mul, ← pow_add, Nat.sub_add_cancel h3, one_pow, one_mul] at h1
  have e (c d : Shifts) (G : SpinConfiguration N → ℝ) : act c (act d G) = act d (act c G) := by
    rw [← act_mul, mul_comm, act_mul]
  have e1 (i : ℕ) (G : SpinConfiguration N → ℝ) :
      act (tau n.v ^ m) (act (tau n.v ^ i) G) = act (tau n.v ^ (m + i)) G := by
    rw [← act_mul, ← pow_add]
  have h2 := fade_bound hr hu' hK hb' hm ((hA (2 * m)).above h)
  rw [e1, e (fade m u'), show m + 2 * m = 3 * m by ring] at h2
  have h4 := fade_bound hr hu hK hb hm ((hA m).above (hf hu' h))
  rw [e1, e (fade m u), ← two_mul] at h4
  have h5 := even_bound hr hm (hf hu (hf hu' h))
  rw [act_mul, act_mul]
  calc _ ≤ _ := h1.trans h2
    _ ≤ 2 * (1 + K) * (2 * (1 + K) *
        size ν n k (act (even m n.v) (act (fade m u) (act (fade m u') F)))) :=
        mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hc)) hc
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
