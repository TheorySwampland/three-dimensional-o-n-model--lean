module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Integrated

/-! Monomials of an external factor and their coefficients under local
readout. Degree two allows the Hessian to be tested by evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι Ω : Type} {w f : Poly ι} {d : ℕ} {S : Finset ι}

theorem Degree.add (hw : Degree d w) (hf : Degree d f) : Degree d (w + f) := by
  intro s hs
  by_cases h : w s = 0
  · exact hf _ (by simpa [h] using hs)
  exact hw _ h

theorem Supported.add (hw : Supported S w) (hf : Supported S f) : Supported S (w + f) := by
  intro s hs
  by_cases h : w s = 0
  · exact hf _ (by simpa [h] using hs)
  exact hw _ h

variable [DecidableEq ι]

def monomial (s : Finset ι) (a : ℝ) : Poly ι := fun t => if t = s then a else 0

theorem monomial_degree {s : Finset ι} (hs : s.card = d) (a : ℝ) :
    Degree d (monomial s a) := by
  intro t ht
  by_cases h : t = s
  · exact h ▸ hs
  simp [monomial,h] at ht

theorem monomial_supported {s : Finset ι} (hs : s ⊆ S) (a : ℝ) :
    Supported S (monomial s a) := by
  intro t ht
  by_cases h : t = s
  · exact h ▸ hs
  simp [monomial,h] at ht

theorem monomial_nonneg {a : ℝ} (ha : 0 ≤ a) (s : Finset ι) : 0 ≤ monomial s a := by
  intro t
  change 0 ≤ _
  unfold monomial
  split
  · exact ha
  · exact le_rfl

theorem factor_add (R U : Finset ι) (w f : Poly ι) (x : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (w + f) x H ω = factor R U w x H ω + factor R U f x H ω := by
  simp only [factor,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

theorem factor_monomial {s U : Finset ι} (hs : s ⊆ U) (R : Finset ι)
    (a : ℝ) (x : ι → ℝ) (H : Finset ι → Ω → ℂ) (ω : Ω) :
    factor R U (monomial s a) x H ω = (a : ℂ) * (H s ω * ((∏ i ∈ s \ R, x i : ℝ) : ℂ)) := by
  rw [factor,Finset.sum_eq_single_of_mem s (Finset.mem_powerset.mpr hs)]
  · simp [monomial]
  · intro t _ h
    simp [monomial,h]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem value_add (w f : Poly ι) (x : ι → ℝ) : value (w+f) x = value w x + value f x := by
  simp only [value,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem value_monomial (s : Finset ι) (a : ℝ) (x : ι → ℝ) :
    value (monomial s a) x = a * ∏ i ∈ s, x i := by
  simp [value,monomial,ite_mul]

theorem Degree.hess_two (hw : Degree 2 w) (x : ι → ℝ) :
    form (hess w) x x = 2 * value w x := by
  have h := hw.form_replicate (d := 0) x x x
  rw [(hw.diff_of_succ x).euler,hw.euler] at h
  simpa using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
