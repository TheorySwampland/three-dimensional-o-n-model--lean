module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Density

/-! Kernels with lattice symbols form a real vector space. The response
coefficient is therefore bilinear in the two generators of the twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator

open Filter MeasureTheory
open scoped InnerProductSpace Topology

section Symbol

variable {K K' : Site → ℝ} {d : Momentum} {F F' : Momentum → ℂ}

theorem integrableOn_phase (hF : IntegrableOn F zone) (x : Site) (d : Momentum) :
    IntegrableOn (fun k => Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) + d i) : ℝ)) * F k)
      zone := by
  refine Integrable.bdd_mul (c := 1) hF (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun k => ?_)
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem hasSymbol_zero (d : Momentum) : HasSymbol (fun _ => 0) d (fun _ => 0) :=
  ⟨integrable_zero _ _ _, continuousOn_const, fun x => by simp⟩

theorem hasSymbol_add (h : HasSymbol K d F) (h' : HasSymbol K' d F') :
    HasSymbol (fun x => K x + K' x) d (fun k => F k + F' k) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun x => ?_⟩
  simp only [mul_add (Complex.exp _)]
  rw [integral_add (integrableOn_phase h.1 x d) (integrableOn_phase h'.1 x d), add_div,
    ← h.2.2 x, ← h'.2.2 x, Complex.ofReal_add]

theorem hasSymbol_smul (c : ℝ) (h : HasSymbol K d F) :
    HasSymbol (fun x => c * K x) d (fun k => (c : ℂ) * F k) := by
  refine ⟨h.1.const_mul _, continuousOn_const.mul h.2.1, fun x => ?_⟩
  simp only [mul_left_comm _ (c : ℂ)]
  rw [integral_const_mul, mul_div_assoc, ← h.2.2 x, Complex.ofReal_mul]

end Symbol

variable {N : ℕ+} {β β' r r' : ℝ} {ν ν' : ProbabilityMeasure (SpinConfiguration N)}
  {T T' S S' : SpinSpace N →L[ℝ] SpinSpace N}

/-- The response reads the state and the generators only through the twist kernel. -/
theorem response_congr (h : ∀ i j x, twist β ν T S i j x = twist β' ν' T' S' i j x) :
    HasResponse β ν T S r ↔ HasResponse β' ν' T' S' r := by
  have he (i j) : twist β ν T S i j = twist β' ν' T' S' i j := funext (h i j)
  simp only [HasResponse, he]

theorem response_of_twist_zero (h : ∀ i j x, twist β ν T S i j x = 0) :
    HasResponse β ν T S 0 := by
  intro i j
  refine ⟨fun _ => 0, ?_, by simp⟩
  rw [funext (h i j)]
  exact hasSymbol_zero _

theorem response_add_left (h : HasResponse β ν T S r) (h' : HasResponse β ν T' S r') :
    HasResponse β ν (T + T') S (r + r') := by
  intro i j
  obtain ⟨F, hF, hl⟩ := h i j
  obtain ⟨F', hF', hl'⟩ := h' i j
  refine ⟨fun k => F k + F' k, ?_, ?_⟩
  · rw [show twist β ν (T + T') S i j = _ from funext fun _ => twist_add_left]
    exact hasSymbol_add hF hF'
  · refine ((hl.add hl').congr fun k => ?_).trans_eq (by rw [add_zero])
    push_cast
    ring

theorem response_add_right (h : HasResponse β ν T S r) (h' : HasResponse β ν T S' r') :
    HasResponse β ν T (S + S') (r + r') := by
  intro i j
  obtain ⟨F, hF, hl⟩ := h i j
  obtain ⟨F', hF', hl'⟩ := h' i j
  refine ⟨fun k => F k + F' k, ?_, ?_⟩
  · rw [show twist β ν T (S + S') i j = _ from funext fun _ => twist_add_right]
    exact hasSymbol_add hF hF'
  · refine ((hl.add hl').congr fun k => ?_).trans_eq (by rw [add_zero])
    push_cast
    ring

theorem response_smul_left (c : ℝ) (h : HasResponse β ν T S r) :
    HasResponse β ν (c • T) S (c * r) := by
  intro i j
  obtain ⟨F, hF, hl⟩ := h i j
  refine ⟨fun k => (c : ℂ) * F k, ?_, ?_⟩
  · rw [show twist β ν (c • T) S i j = _ from funext fun _ => twist_smul_left c]
    exact hasSymbol_smul c hF
  · refine ((hl.const_mul (c : ℂ)).congr fun k => ?_).trans_eq (by rw [mul_zero])
    push_cast
    ring

theorem response_smul_right (c : ℝ) (h : HasResponse β ν T S r) :
    HasResponse β ν T (c • S) (c * r) := by
  intro i j
  obtain ⟨F, hF, hl⟩ := h i j
  refine ⟨fun k => (c : ℂ) * F k, ?_, ?_⟩
  · rw [show twist β ν T (c • S) i j = _ from funext fun _ => twist_smul_right c]
    exact hasSymbol_smul c hF
  · refine ((hl.const_mul (c : ℂ)).congr fun k => ?_).trans_eq (by rw [mul_zero])
    push_cast
    ring

theorem twist_zero_left {i j : Fin 3} {x : Site} : twist β ν 0 S i j x = 0 := by
  simp [twist_eq_integral, density, current]

theorem twist_zero_right {i j : Fin 3} {x : Site} : twist β ν T 0 i j x = 0 := by
  simp [twist_eq_integral, density, current]

variable {ι : Type*} (s : Finset ι) {c : ι → ℝ} {A : ι → SpinSpace N →L[ℝ] SpinSpace N}

theorem response_sum_left (h : ∀ a ∈ s, HasResponse β ν (A a) S (c a)) :
    HasResponse β ν (∑ a ∈ s, A a) S (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using response_of_twist_zero fun _ _ _ => twist_zero_left
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact response_add_left (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem response_sum_right (h : ∀ a ∈ s, HasResponse β ν T (A a) (c a)) :
    HasResponse β ν T (∑ a ∈ s, A a) (∑ a ∈ s, c a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using response_of_twist_zero fun _ _ _ => twist_zero_right
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact response_add_right (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator
end
