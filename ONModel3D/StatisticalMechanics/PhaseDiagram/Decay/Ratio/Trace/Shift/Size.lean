module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Action

/-! The seminorm of the reflected form of one plane and the operator bounds for combinations
of translations, ward/flux/cone.md. A bound holds at every level at once and for every
observable above the level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {k j : ℤ}
  {F G : SpinConfiguration N → ℝ} {a b : Site} {c d c' d' : Shifts} {β γ M : ℝ}

/-- The seminorm of the plane at level `k`. -/
def size (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (F : SpinConfiguration N → ℝ) : ℝ := √(form ν n k F F)

theorem size_nonneg : 0 ≤ size ν n k F := Real.sqrt_nonneg _

theorem size_sq (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n k F) :
    size ν n k F ^ 2 = form ν n k F F := Real.sq_sqrt (form_nonneg hr h)

theorem size_le (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n k F) (hM : 0 ≤ M)
    (hF : form ν n k F F ≤ M ^ 2) : size ν n k F ≤ M :=
  le_of_sq_le_sq (by rwa [size_sq hr h]) hM

theorem size_smul (hF : Continuous F) (t : ℝ) (hr : IsReflectionPositiveState ν.toMeasure) :
    size ν n k (t • F) = |t| * size ν n k F := by
  rw [size, form_smul_left, form_comm hr hF (hF.const_smul t), form_smul_left, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self_eq_abs, size]

theorem form_le (hr : IsReflectionPositiveState ν.toMeasure) (hF : Above n k F)
    (hG : Above n k G) : |form ν n k F G| ≤ size ν n k F * size ν n k G := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg size_nonneg size_nonneg)
  rw [mul_pow, size_sq hr hF, size_sq hr hG]
  exact form_sq_le hr hF hG

theorem size_add_le (hr : IsReflectionPositiveState ν.toMeasure) (hF : Above n k F)
    (hG : Above n k G) : size ν n k (F + G) ≤ size ν n k F + size ν n k G := by
  refine size_le hr (hF.add hG) (add_nonneg size_nonneg size_nonneg) ?_
  have c1 := hF.continuous
  have c2 := hG.continuous
  rw [form_add_left c1 c2 (c1.add c2), form_comm hr c1 (c1.add c2), form_comm hr c2 (c1.add c2),
    form_add_left c1 c2 c1, form_add_left c1 c2 c2, form_comm hr c2 c1, add_sq, size_sq hr hF,
    size_sq hr hG]
  linarith [le_of_abs_le (form_le hr hF hG)]

theorem size_mono (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n j F) (hk : k ≤ j) :
    size ν n k F ≤ size ν n j F := Real.sqrt_le_sqrt (form_mono hr h hk)

theorem size_shift (hr : IsReflectionPositiveState ν.toMeasure) (hF : Continuous F) (a : Site) :
    size ν n k (shift a F) = size ν n (k - n.ht a) F := by
  rw [size, form_shift hr hF, size]

theorem size_le_bound (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n k F)
    (hM : ∀ σ, |F σ| ≤ M) : size ν n k F ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ν.toMeasure.nonempty_of_neZero.some)
  refine size_le hr h hM0 ?_
  have h1 := norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
    (f := fun σ => F σ * F (σ ∘ n.mirror k)) (C := M ^ 2) (.of_forall fun σ => by
      rw [norm_mul, sq]
      exact mul_le_mul (hM _) (hM _) (norm_nonneg _) hM0)
  rw [probReal_univ, mul_one] at h1
  exact (le_abs_self _).trans h1

theorem act_eq (c : Shifts) (F : SpinConfiguration N → ℝ) :
    act c F = ∑ a ∈ c.coeff.support, c.coeff a • shift a F := by
  rw [act, AddMonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl

theorem continuous_act (c : Shifts) (hF : Continuous F) : Continuous (act c F) := by
  rw [act_eq]
  have h (a : Site) : Continuous (shift a F) :=
    hF.comp (continuous_pi fun x => continuous_apply (x + a))
  exact Finset.sum_induction _ Continuous (fun _ _ => Continuous.add) continuous_const
    fun a _ => (h a).const_smul (c.coeff a)

/-- A combination that preserves the observables above every level, with a bound for its
norm in every plane. -/
structure IsBound (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (c : Shifts)
    (β : ℝ) : Prop where
  above : ∀ {k F}, Above (N := N) n k F → Above n k (act c F)
  bound : ∀ {k F}, Above n k F → size ν n k (act c F) ≤ β * size ν n k F

namespace IsBound

theorem mono (h : IsBound ν n c β) (hb : β ≤ γ) : IsBound ν n c γ :=
  ⟨h.above, fun hF => (h.bound hF).trans (mul_le_mul_of_nonneg_right hb size_nonneg)⟩

theorem one : IsBound ν n 1 1 :=
  ⟨fun h => by simpa using h, fun h => by simp⟩

theorem tau (hr : IsReflectionPositiveState ν.toMeasure) (ha : 0 ≤ n.ht a) :
    IsBound ν n (tau a) 1 :=
  ⟨fun h => by
    rw [act_tau]
    exact (h.shift a).mono (by omega), fun h => by
    rw [act_tau, size_shift hr h.continuous, one_mul]
    exact size_mono hr h (by omega)⟩

theorem mul (h : IsBound ν n c β) (h' : IsBound ν n d γ) (hb : 0 ≤ β) :
    IsBound ν n (c * d) (β * γ) :=
  ⟨fun hF => by
    rw [act_mul]
    exact h.above (h'.above hF), fun hF => by
    rw [act_mul, mul_assoc]
    exact (h.bound (h'.above hF)).trans (mul_le_mul_of_nonneg_left (h'.bound hF) hb)⟩

theorem pow (h : IsBound ν n c β) (hb : 0 ≤ β) (m : ℕ) : IsBound ν n (c ^ m) (β ^ m) := by
  induction m with
  | zero => simpa using one
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (pow_nonneg hb m)

theorem smul (hr : IsReflectionPositiveState ν.toMeasure) (h : IsBound ν n c β) (t : ℝ) :
    IsBound ν n (t • c) (|t| * β) :=
  ⟨fun hF => by
    rw [map_smul, LinearMap.smul_apply]
    exact (h.above hF).smul t, fun hF => by
    rw [map_smul, LinearMap.smul_apply, size_smul (h.above hF).continuous t hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound hF) (abs_nonneg t)⟩

theorem add (hr : IsReflectionPositiveState ν.toMeasure) (h : IsBound ν n c β)
    (h' : IsBound ν n d γ) : IsBound ν n (c + d) (β + γ) :=
  ⟨fun hF => by
    rw [map_add, LinearMap.add_apply]
    exact (h.above hF).add (h'.above hF), fun hF => by
    rw [map_add, LinearMap.add_apply, add_mul]
    exact (size_add_le hr (h.above hF) (h'.above hF)).trans (add_le_add (h.bound hF) (h'.bound hF))⟩

theorem sub (hr : IsReflectionPositiveState ν.toMeasure) (h : IsBound ν n c β)
    (h' : IsBound ν n d γ) : IsBound ν n (c - d) (β + γ) := by
  have h1 := h.add hr (h'.smul hr (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h1

theorem sum (hr : IsReflectionPositiveState ν.toMeasure) {ι : Type*} (s : Finset ι)
    {f : ι → Shifts} {g : ι → ℝ} (h : ∀ i ∈ s, IsBound ν n (f i) (g i)) :
    IsBound ν n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (ν := ν) (n := n)).smul hr 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hr
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end IsBound

/-- Two combinations are adjoint in every plane. -/
def Adjoint (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (c d : Shifts) : Prop :=
  ∀ ⦃k F G⦄, Continuous F → Continuous G → form ν n k (act c F) G = form ν n k F (act d G)

namespace Adjoint

theorem tau (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal) (a : Site) :
    Adjoint ν n (tau a) (tau (turn n a)) := fun k F G hF hG => by
  rw [act_tau, act_tau]
  exact form_shift_left hr hF hG a

theorem one : Adjoint ν n 1 1 := fun k F G _ _ => by simp

theorem mul (h : Adjoint ν n c d) (h' : Adjoint ν n c' d') : Adjoint ν n (c * c') (d * d') :=
  fun k F G hF hG => by
    rw [act_mul, h (continuous_act _ hF) hG, h' hF (continuous_act _ hG), ← act_mul, mul_comm]

theorem pow (h : Adjoint ν n c d) (m : ℕ) : Adjoint ν n (c ^ m) (d ^ m) := by
  induction m with
  | zero => simpa using one
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem sub (hr : IsReflectionPositiveState ν.toMeasure) (h : Adjoint ν n c d)
    (h' : Adjoint ν n c' d') : Adjoint ν n (c - c') (d - d') := fun k F G hF hG => by
  have e (u v : Shifts) (H : SpinConfiguration N → ℝ) : act (u - v) H = act u H + (-1 : ℝ) • act v H := by
    rw [map_sub, LinearMap.sub_apply, neg_one_smul, sub_eq_add_neg]
  have c1 := continuous_act c hF
  have c2 := (continuous_act c' hF).const_smul (-1 : ℝ)
  have c3 := continuous_act d hG
  have c4 := (continuous_act d' hG).const_smul (-1 : ℝ)
  rw [e, e, form_add_left c1 c2 hG, form_smul_left, h hF hG, h' hF hG, form_comm hr hF (c3.add c4),
    form_add_left c3 c4 hF, form_smul_left, form_comm hr c3 hF,
    form_comm hr (continuous_act d' hG) hF]

end Adjoint

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
