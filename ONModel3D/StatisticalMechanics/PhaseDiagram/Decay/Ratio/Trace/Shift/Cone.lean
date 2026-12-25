module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Step

/-! The joint cone of the transfer and the transverse translations, ward/flux/cone.md (1), as
an operator bound: a transverse difference after `l` steps along the normal has norm at most
`144 / (l + 1)`. The coordinate frame and the diagonal frame bound each other. A moment of
one frame is read in the other one, where one of its two factors is a step along the normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n m o : Normal} {k : ℤ}
  {F G : SpinConfiguration N → ℝ} {c : Shifts} {u w : Site} {p q l : ℕ} {β : ℝ}

theorem exists_above (hF : Continuous F) {S : Finset Site} (hS : DependsOn F S) (n : Normal) :
    ∃ k : ℤ, Above n k F := by
  obtain ⟨k, hk⟩ := (S.image n.ht).bddBelow
  exact ⟨k, hF, S, hS, fun x hx => hk (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))⟩

/-- An observable reflected in a high plane lies above it. -/
theorem exists_reflect (hG : Continuous G) {S : Finset Site} (hS : DependsOn G S) (n : Normal) :
    ∃ k : ℤ, Above n k fun σ => G (σ ∘ n.mirror k) := by
  classical
  obtain ⟨k, hk⟩ := (S.image n.ht).bddAbove
  refine ⟨k, continuous_mirror hG n k, S.image (n.mirror k), fun σ τ h => hS fun x hx => ?_,
    fun x hx => ?_⟩
  · exact h _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := hk (Finset.mem_coe.mpr (Finset.mem_image_of_mem n.ht hy))
    rw [n.ht_mirror]
    omega

theorem tau_bound (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal) :
    IsBound ν n (tau n.v) 1 := .tau hr (by rw [n.ht_v]; norm_num)

/-- More steps along the normal keep a bound. -/
theorem raise (hr : IsReflectionPositiveState ν.toMeasure)
    (h : IsBound ν n (c * tau n.v ^ p) β) (hβ : 0 ≤ β) (hp : p ≤ l) :
    IsBound ν n (c * tau n.v ^ l) β := by
  have h1 := h.mul ((tau_bound hr n).pow zero_le_one (l - p)) hβ
  rwa [one_pow, mul_one, mul_assoc, ← pow_add, Nat.add_sub_cancel' hp] at h1

/-- The moments of a product of the two differences, for any two local observables. -/
theorem moment (hr : IsReflectionPositiveState ν.toMeasure) (hw : n.ht w = 0) (hβ : 0 ≤ β)
    (hb : IsBound ν n ((tau u - 1) * tau n.v ^ p) β) (hF : Continuous F) {S : Finset Site}
    (hS : DependsOn F S) (hG : Continuous G) {T : Finset Site} (hT : DependsOn G T) :
    ∃ C : ℝ, ∀ᶠ i : ℕ in atTop,
      ∫ σ, G σ * act (((tau n.v - 1) * (tau u - 1) * (tau n.v ^ (2 * p + 2) * tau w)) ^ i) F σ
        ∂ν.toMeasure ≤ C * (1 / (2 * p + 1) * β) ^ i := by
  obtain ⟨a, ha⟩ := exists_above hF hS n
  obtain ⟨b, hb'⟩ := exists_reflect hG hT n
  obtain ⟨M, hM⟩ := (isCompact_range hF.abs).bddAbove
  have hM' (σ) : |F σ| ≤ M := hM ⟨σ, rfl⟩
  refine ⟨size ν n b (fun σ => G (σ ∘ n.mirror b)) * M, ?_⟩
  filter_upwards [eventually_ge_atTop (b - a).toNat] with i hi
  set c := ((tau n.v - 1) * tau n.v ^ p) ^ i * ((tau u - 1) * tau n.v ^ p) ^ i * tau n.v ^ i with hc
  have e1 : ((tau n.v - 1) * (tau u - 1) * (tau n.v ^ (2 * p + 2) * tau w)) ^ i =
      c * tau (i • (n.v + w)) := by
    rw [hc, tau_nsmul, tau_add]
    simp only [mul_pow, ← pow_mul]
    ring
  have hα : (0:ℝ) ≤ 1 / (2 * p + 1) := by positivity
  have hcb : IsBound ν n c ((1 / (2 * p + 1) * β) ^ i) := by
    have h1 := (((step hr n p).pow hα i).mul (hb.pow hβ i) (pow_nonneg hα i)).mul
      ((tau_bound hr n).pow zero_le_one i) (mul_nonneg (pow_nonneg hα i) (pow_nonneg hβ i))
    rwa [one_pow, mul_one, ← mul_pow (1 / (2 * (p:ℝ) + 1)) β] at h1
  have hs : Above n b (shift (i • (n.v + w)) F) := (ha.shift _).mono (by
    have h2 : i • (2:ℤ) = i * 2 := nsmul_eq_mul _ _
    rw [map_nsmul, map_add, n.ht_v, hw, add_zero, h2]
    omega)
  have hsM : size ν n b (shift (i • (n.v + w)) F) ≤ M := size_le_bound hr hs fun σ => hM' _
  have hH := continuous_act c hs.continuous
  have e2 : ∫ σ, G σ * act (c * tau (i • (n.v + w))) F σ ∂ν.toMeasure =
      form ν n b (fun σ => G (σ ∘ n.mirror b)) (act c (shift (i • (n.v + w)) F)) := by
    rw [act_mul, act_tau]
    exact (integral_preserving (n.mirror_preserving hr b) (hG.mul hH)).symm
  rw [e1, e2]
  refine (le_of_abs_le (form_le hr hb' (hcb.above hs))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hcb.bound hs).trans ?_) size_nonneg
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hsM (pow_nonneg (mul_nonneg hα hβ) i)

/-- The bound in the frame `n` for its transverse direction `u` gives a bound for the same
two directions in a frame `o` whose mirrors exchange them. -/
theorem exchange (hr : IsReflectionPositiveState ν.toMeasure) (hw : n.ht w = 0) (hβ : 0 ≤ β)
    (hb : IsBound ν n ((tau u - 1) * tau n.v ^ p) β) (h1 : turn o n.v = u) (h2 : turn o u = n.v)
    (h3 : 0 ≤ o.ht n.v) (h4 : 0 ≤ o.ht u)
    (hq : tau o.v ^ (2 * q) = tau n.v ^ (2 * p + 2) * tau w) :
    IsBound ν o ((tau n.v - 1) * tau o.v ^ q) √(1 / (2 * p + 1) * β) := by
  have hA := (tau_bound hr o).pow zero_le_one q
  have bc := ((IsBound.tau hr h3).sub hr .one).mul hA (by norm_num)
  have bd := ((IsBound.tau hr h4).sub hr .one).mul hA (by norm_num)
  have a1 := Adjoint.tau hr o n.v
  have a2 := Adjoint.tau hr o u
  rw [h1] at a1
  rw [h2] at a2
  have aA := (adjoint_normal hr o).pow q
  have a3 := (a1.sub hr .one).mul aA
  have a4 := (a2.sub hr .one).mul aA
  set c := (tau n.v - 1) * tau o.v ^ q with hc
  set d := (tau u - 1) * tau o.v ^ q with hd
  have hdc : d * c = (tau n.v - 1) * (tau u - 1) * (tau n.v ^ (2 * p + 2) * tau w) := by
    rw [← hq, hc, hd]
    ring
  have hθ : 0 ≤ 1 / (2 * p + 1) * β := mul_nonneg (by positivity) hβ
  refine ⟨bc.above, fun {k F} h => size_le hr (bc.above h)
    (mul_nonneg (Real.sqrt_nonneg _) size_nonneg) ?_⟩
  obtain ⟨S, hS, -⟩ := h.support
  have hG : DependsOn (fun σ => F (σ ∘ o.mirror k)) (S.image (o.mirror k)) := by
    classical
    exact fun σ τ hs => hS fun x hx => hs _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  obtain ⟨C, hC⟩ := moment hr hw hβ hb h.continuous hS (continuous_mirror h.continuous o k) hG
  have hi := iterate hr (n := o) (B := d * c) (fun h => by
    rw [act_mul]
    exact bd.above (bc.above h)) (by
      have := a4.mul a3
      rwa [mul_comm c d] at this) h (C := C) hθ (hC.mono fun i hi => by
        rw [← hdc] at hi
        refine le_trans (le_of_eq ?_) hi
        have hH := continuous_act ((d * c) ^ i) h.continuous
        have := integral_preserving (o.mirror_preserving hr k)
          (F := fun σ => F (σ ∘ o.mirror k) * act ((d * c) ^ i) F σ)
          ((continuous_mirror h.continuous o k).mul hH)
        rw [← this, form]
        exact integral_congr_ae (.of_forall fun σ => by
          beta_reduce
          rw [comp_mirror]))
  rw [a3 h.continuous (continuous_act _ h.continuous), ← act_mul, mul_pow, Real.sq_sqrt hθ,
    size_sq hr h]
  exact hi

/-- A coordinate normal `n`, a transverse unit vector `u`, and the diagonal normal `n + u`. -/
structure Oblique (n m : Normal) (u : Site) : Prop where
  flat : n.ht u = 0
  sum : m.v = n.v + u
  lift : m.ht n.v = 1

theorem cone_step {β P : ℝ} (hP : 1 ≤ P) (hβ : β = 144 / P) {a : ℝ} (ha : P ≤ a) :
    2 * √(1 / a * β) ≤ 24 / P := by
  have hP0 : 0 < P := by linarith
  have h1 : 1 / a * β ≤ (12 / P) ^ 2 := by
    rw [hβ, div_pow, one_div_mul_eq_div, div_div]
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) (by nlinarith)
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by positivity)] at h2
  calc _ ≤ 2 * (12 / P) := by linarith
    _ = 24 / P := by ring

/-- The cone in both frames. -/
theorem Oblique.cone (hr : IsReflectionPositiveState ν.toMeasure) (h : Oblique n m u) (l : ℕ) :
    IsBound ν n ((tau u - 1) * tau n.v ^ l) (144 / (l + 1)) ∧
      IsBound ν m ((tau (n.v - u) - 1) * tau m.v ^ l) (144 / (l + 1)) := by
  have hmu : m.ht u = 1 := by
    have h1 := m.ht_v
    rw [h.sum, map_add, h.lift] at h1
    omega
  have hm' : m.ht (n.v - u) = 0 := by rw [map_sub, h.lift, hmu, sub_self]
  have hnm : n.ht m.v = 2 := by rw [h.sum, map_add, n.ht_v, h.flat, add_zero]
  have hnu : n.ht (n.v - u) = 2 := by rw [map_sub, n.ht_v, h.flat, sub_zero]
  have t1 : tau m.v = tau n.v * tau u := by rw [h.sum, tau_add]
  have t2 : tau n.v ^ 2 = tau m.v * tau (n.v - u) := by
    rw [← tau_nsmul, ← tau_add, h.sum]
    congr 1
    module
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  have hl0 : (0:ℝ) < l + 1 := by positivity
  rcases Nat.lt_or_ge l 4 with hl | hl
  · have h2 : (1:ℝ) + 1 ≤ 144 / (l + 1) := by
      rw [le_div_iff₀ hl0]
      have : (l:ℝ) ≤ 3 := by exact_mod_cast (show l ≤ 3 by omega)
      linarith
    have key {n : Normal} {a : Site} (ha : n.ht a = 0) :
        IsBound ν n ((tau a - 1) * tau n.v ^ l) (144 / (l + 1)) := by
      have h3 := (((IsBound.tau hr ha.ge).sub hr .one).mul ((tau_bound hr n).pow zero_le_one l)
        (by norm_num)).mono (γ := 144 / (l + 1)) (by rwa [one_pow, mul_one])
      exact h3
    exact ⟨key h.flat, key hm'⟩
  · obtain ⟨p, hp⟩ : ∃ p, l = 2 * p + 3 ∨ l = 2 * p + 4 := ⟨(l - 3) / 2, by omega⟩
    obtain ⟨i1, i2⟩ := ih p (by omega)
    have hP : (1:ℝ) ≤ p + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hβ : (0:ℝ) ≤ 144 / (p + 1) := by positivity
    have hs := cone_step hP rfl (show (p:ℝ) + 1 ≤ 2 * p + 1 by linarith [Nat.cast_nonneg (α := ℝ) p])
    have hs0 : 0 ≤ √(1 / (2 * (p:ℝ) + 1) * (144 / (p + 1))) := Real.sqrt_nonneg _
    have hlp : (l:ℝ) + 1 ≤ 5 * (p + 1) := by exact_mod_cast (show l + 1 ≤ 5 * (p + 1) by omega)
    have hfin : 24 / ((p:ℝ) + 1) + 1 / (p + 1) ≤ 144 / (l + 1) := by
      rw [← add_div, div_le_div_iff₀ (by linarith) hl0]
      nlinarith
    have hα (a : ℝ) (ha : (p:ℝ) + 1 ≤ a) : 1 / a ≤ 1 / ((p:ℝ) + 1) :=
      one_div_le_one_div_of_le (by linarith) ha
    constructor
    · have b1 := exchange (o := n) (q := 2 * p + 2) (w := (2 * p + 2) • (n.v - u)) hr
        (by rw [map_nsmul, hm', smul_zero]) hβ i2
        (by rw [turn, hnm, h.sum]; module) (by rw [turn, hnu, h.sum]; module)
        (by rw [hnm]; norm_num) (by rw [hnu]; norm_num)
        (by rw [pow_mul, t2, mul_pow, tau_nsmul])
      have b2 := b1.sub hr (step hr n (2 * p + 2))
      have e : (tau m.v - 1) * tau n.v ^ (2 * p + 2) - (tau n.v - 1) * tau n.v ^ (2 * p + 2) =
          (tau u - 1) * tau n.v ^ (2 * p + 3) := by
        rw [t1]
        ring
      rw [e] at b2
      refine (raise hr b2 (by positivity) (by omega)).mono (le_trans ?_ hfin)
      refine add_le_add (by linarith) (hα _ ?_)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) p]
    · have b1 := exchange (o := m) (q := p + 1) (w := (2 * p + 2) • u) hr
        (by rw [map_nsmul, h.flat, smul_zero]) hβ i1
        (by rw [turn, h.lift, h.sum]; module) (by rw [turn, hmu, h.sum]; module)
        (by rw [h.lift]; norm_num) (by rw [hmu]; norm_num)
        (by rw [show 2 * (p + 1) = 2 * p + 2 by ring, t1, mul_pow, tau_nsmul])
      have b0 : IsBound ν m (tau n.v + 1) (1 + 1) :=
        (IsBound.tau hr (by rw [h.lift]; norm_num)).add hr .one
      have b2 := (b0.mul b1 (by norm_num)).sub hr (step hr m (p + 1))
      have e : (tau n.v + 1) * ((tau n.v - 1) * tau m.v ^ (p + 1)) - (tau m.v - 1) * tau m.v ^ (p + 1) =
          (tau (n.v - u) - 1) * tau m.v ^ (p + 2) := by
        calc _ = (tau n.v ^ 2 - tau m.v) * tau m.v ^ (p + 1) := by ring
          _ = _ := by
            rw [t2]
            ring
      rw [e] at b2
      refine (raise hr b2 (by positivity) (by omega)).mono (le_trans ?_ hfin)
      refine add_le_add (by linarith) (hα _ ?_)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) p]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
