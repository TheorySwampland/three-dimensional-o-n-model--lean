module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Basis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Traverse

/-! For two tensors with orthogonal real parts there is a contraction, invariant under the
exchange of its arguments on any set of slots, which reads the first as itself and the
second with the opposite sign, dimer-hit/color-wick.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open scoped ComplexConjugate


section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The component of a tensor on a product vector. -/
def component {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → κ → ℂ) (F : (ι → κ) → ℂ) : ℂ :=
  ∑ α, (∏ k, g k (α k)) * F α

omit [DecidableEq κ] in
theorem sum_cons {n : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (n + 1) → κ) → M) :
    ∑ α, F α = ∑ c, ∑ β : Fin n → κ, F (Fin.cons c β) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => κ).sum_comp, Fintype.sum_prod_type]
  rfl

theorem exists_product_basis : ∀ (n : ℕ) (P U : (Fin n → κ) → ℂ), (∑ α, conj (P α) * U α).re = 0 →
    ∃ g : (Fin n → κ) → Fin n → κ → ℂ,
      (∀ F : (Fin n → κ) → ℂ, ∑ ω, ‖component (g ω) F‖ ^ 2 = ∑ α, ‖F α‖ ^ 2) ∧
      ∀ ω, (conj (component (g ω) P) * component (g ω) U).re = 0 := by
  intro n
  induction n with
  | zero =>
    intro P U h
    refine ⟨fun _ k => k.elim0, fun F => ?_, fun ω => ?_⟩
    · simp [component]
    · simpa [component] using h
  | succ n ih =>
    intro P U h
    obtain ⟨g, hg, hz⟩ := exists_isotropic (fun c d => ∑ β : Fin n → κ,
      conj (P (Fin.cons c β)) * U (Fin.cons d β)) (by rw [← sum_cons (F := fun α => conj (P α) * U α), h])
    have hp (a : κ) := ih (fun β => ∑ c, g a c * P (Fin.cons c β))
      (fun β => ∑ c, g a c * U (Fin.cons c β)) (by
        rw [← hz a]
        congr 1
        simp only [map_sum, map_mul, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun β _ => ?_
        ring)
    choose e he hr using hp
    let G : (Fin (n + 1) → κ) → Fin (n + 1) → κ → ℂ := fun ω =>
      Fin.cons (g (ω 0)) (e (ω 0) fun k => ω k.succ)
    have hG (a : κ) (ω : Fin n → κ) (F : (Fin (n + 1) → κ) → ℂ) :
        component (G (Fin.cons a ω)) F =
          component (e a ω) fun β => ∑ c, g a c * F (Fin.cons c β) := by
      rw [component, sum_cons, Finset.sum_comm, component]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [G, Fin.cons_zero, Fin.cons_succ]
      ring
    refine ⟨G, fun F => ?_, fun ω => ?_⟩
    · rw [sum_cons, sum_cons (F := fun α => ‖F α‖ ^ 2)]
      simp only [hG, he]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ))]
      exact Finset.sum_congr rfl fun β _ => hg fun c => F (Fin.cons c β)
    · rw [← Fin.cons_self_tail ω, hG, hG]
      exact hr _ _

/-- A phase which turns one number into its conjugate and the other into minus its conjugate. -/
theorem exists_phase {p u : ℂ} (h : (conj p * u).re = 0) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ θ * p = conj p ∧ θ * u = -conj u := by
  by_cases hp : p = 0
  · by_cases hu : u = 0
    · exact ⟨1, by simp, by simp [hp], by simp [hu]⟩
    · refine ⟨-(conj u / u), ?_, by simp [hp], by field_simp⟩
      rw [norm_neg, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hu)]
  · refine ⟨conj p / p, ?_, by field_simp, ?_⟩
    · rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hp)]
    · have h1 : conj p * u + p * conj u = 0 := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.zero_re] at h ⊢
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.zero_im]
          ring
      field_simp
      linear_combination h1

end

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_twist (P U : (ι → κ) → ℂ) (h : (∑ α, conj (P α) * U α).re = 0) :
    ∃ B : (ι → κ) → (ι → κ) → ℂ, Twist B ∧
      (∀ D : (ι → κ) → ℂ, form B (fun α β => P α * D β) = ∑ β, conj (P β) * D β) ∧
      ∀ D : (ι → κ) → ℂ, form B (fun α β => U α * D β) = -∑ β, conj (U β) * D β := by
  let s := Fintype.equivFin ι
  let r : (Fin (Fintype.card ι) → κ) ≃ (ι → κ) := s.symm.arrowCongr (Equiv.refl κ)
  obtain ⟨g, hg, hz⟩ := exists_product_basis _ (fun α => P (r α)) (fun α => U (r α)) (by
    rw [r.sum_comp fun α => conj (P α) * U α, h])
  let b : (Fin (Fintype.card ι) → κ) → (ι → κ) → ℂ := fun ω α => ∏ k, g ω (s k) (α k)
  let m : (Fin (Fintype.card ι) → κ) → ((ι → κ) → ℂ) → ℂ := fun ω F => ∑ α, b ω α * F α
  have hm (ω) (F : (ι → κ) → ℂ) : component (g ω) (fun α => F (r α)) = m ω F := by
    change _ = ∑ α, b ω α * F α
    rw [component, ← r.sum_comp fun α => b ω α * F α]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    rw [← s.prod_comp]
    exact Finset.prod_congr rfl fun k _ => by simp [r]
  have hn (F : (ι → κ) → ℂ) : ∑ ω, ‖m ω F‖ ^ 2 = ∑ α, ‖F α‖ ^ 2 := by
    rw [← r.sum_comp fun α => ‖F α‖ ^ 2, ← hg fun α => F (r α)]
    simp only [hm]
  have hi (F D : (ι → κ) → ℂ) : ∑ ω, conj (m ω F) * m ω D = ∑ α, conj (F α) * D α := by
    have hq (x y : ℂ) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (conj x * y).re := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have ha (F D : (ι → κ) → ℂ) (ω) : m ω (fun α => F α + D α) = m ω F + m ω D := by
      simp only [m, mul_add, Finset.sum_add_distrib]
    have hr (F D : (ι → κ) → ℂ) : (∑ ω, conj (m ω F) * m ω D).re = (∑ α, conj (F α) * D α).re := by
      have h1 := hn fun α => F α + D α
      simp only [ha, hq, Finset.sum_add_distrib, hn, ← Finset.mul_sum] at h1
      simp only [Complex.re_sum]
      linarith
    apply Complex.ext (hr F D)
    have h2 := hr F fun α => -Complex.I * D α
    have h3 (ω) : m ω (fun α => -Complex.I * D α) = -Complex.I * m ω D := by
      simp only [m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h4 (x y : ℂ) : (conj x * (-Complex.I * y)).re = (conj x * y).im := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    simpa only [h3, Complex.re_sum, Complex.im_sum, h4] using h2
  choose θ hθ hP hU using fun ω => exists_phase (p := m ω P) (u := m ω U) (by
    rw [← hm, ← hm]
    exact hz ω)
  have hf (X Y : (ι → κ) → ℂ) : form (fun α β => ∑ ω, θ ω * (b ω α * b ω β))
      (fun α β => X α * Y β) = ∑ ω, θ ω * (m ω X * m ω Y) := by
    simp only [form, m, Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun α _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => by ring
  refine ⟨fun α β => ∑ ω, θ ω * (b ω α * b ω β), ⟨fun W α β => ?_, fun X Y => ?_⟩, fun D => ?_,
    fun D => ?_⟩
  · refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [b, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ W
    · rw [mix_mem hk, mix_mem hk, mul_comm]
    · rw [mix_not hk, mix_not hk]
  · have h1 := hf X Y
    rw [form] at h1
    rw [h1, ← hn X, ← hn Y]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, hθ, one_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  · rw [hf, ← hi]
    exact Finset.sum_congr rfl fun ω _ => by rw [← mul_assoc, hP]
  · rw [hf, ← hi, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => by rw [← mul_assoc, hU, neg_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
