module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Mirror

/-! Log convexity of the reflected square along a track of lattice planes.
An exponential envelope with any prefactor therefore implies the same
exponential falloff relative to the initial square. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Dipole
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState seq_antitone)
open scoped ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal}
    {A : Finset Site} {F : Reading} {p : ℕ → ℤ}

private theorem triple (n : Normal) (k l : ℤ) (x : Site) :
    n.mirror k (n.mirror l (n.mirror k x)) = n.mirror (2*k-l) x := by
  rw [Normal.mirror, n.ht_mirror, n.ht_mirror, Normal.mirror, n.ht_mirror,
    Normal.mirror, Normal.mirror, add_assoc, add_assoc, ← add_smul, ← add_smul]
  congr 2
  ring

private theorem echo_reflect (hr : IsReflectionPositiveState ν.toMeasure)
    (hc : Continuous F) (n : Normal) (k l : ℤ) :
    echo ν n l (reflect n k F) = echo ν n (2*k-l) F := by
  let f (σ : SpinConfiguration 2) :=
    (reflect n k F σ * conj (reflect n l (reflect n k F) σ)).re
  have hd := Reflection.complex_continuous hc n k
  have h : Continuous f := Complex.continuous_re.comp (hd.mul
    (Complex.continuous_conj.comp (Reflection.complex_continuous hd n l)))
  have hm := n.mirror_preserving hr k
  have he := integral_map hm.aemeasurable (f := f)
    (by rw [hm.map_eq]; exact h.aestronglyMeasurable)
  rw [hm.map_eq] at he
  refine he.trans (integral_congr_ae (ae_of_all _ fun σ => ?_))
  have he₁ : (σ ∘ n.mirror k) ∘ n.mirror k = σ := by funext x; simp
  have he₂ : ((σ ∘ n.mirror k) ∘ n.mirror l) ∘ n.mirror k = σ ∘ n.mirror (2*k-l) := by
    funext x
    simp only [Function.comp_apply, triple]
  simp only [f, reflect, he₁, he₂]

theorem Track.logConvex (hp : Track n A p) (hr : IsReflectionPositiveState ν.toMeasure)
    (hc : Continuous F) (hf : Local A F) (j : ℕ) :
    echo ν n (p (j+1)) F ^ 2 ≤ echo ν n (p j) F * echo ν n (p (j+2)) F := by
  have he : 2 * p (j+1) - p j = p (j+2) := by cases hp <;> dsimp only <;> omega
  rw [← he, ← echo_reflect hr hc]
  let B := n.mirror (p (j+1)) '' (↑A : Set Site)
  have hb : B.Finite := A.finite_toSet.image _
  have hd : Continuous (reflect n (p (j+1)) F) := Reflection.complex_continuous hc n _
  have hg : ∀ σ τ, Set.EqOn σ τ B →
      reflect n (p (j+1)) F σ = reflect n (p (j+1)) F τ :=
    fun _ _ h => hf _ _ fun x hx => h (Set.mem_image_of_mem _ hx)
  rcases (show (∀ x ∈ A, n.ht x ≤ p j ∧ p j ≤ p (j+1)) ∨
      (∀ x ∈ A, p j ≤ n.ht x ∧ p (j+1) ≤ p j) by
    cases hp with
    | right k h => exact .inl fun x hx => by have := h x hx; dsimp only; omega
    | left k h => exact .inr fun x hx => by have := h x hx; dsimp only; omega) with h | h
  · refine Reflection.complex_sq_le hr n (le_refl (p j)) A.finite_toSet
      (fun x hx => (h x hx).1) hb ?_ hc hf hd hg
    rintro _ ⟨x,hx,rfl⟩
    change p j ≤ n.ht (n.mirror _ x)
    rw [n.ht_mirror]
    have := h x hx
    omega
  · rw [echo, realPair_comm, mul_comm]
    refine Reflection.complex_sq_le hr n (le_refl (p j)) hb ?_ A.finite_toSet
      (fun x hx => (h x hx).1) hd hg hc hf
    rintro _ ⟨x,hx,rfl⟩
    change n.ht (n.mirror _ x) ≤ p j
    rw [n.ht_mirror]
    have := h x hx
    omega

private theorem normalize {a : ℕ → ℝ} {r C : ℝ}
    (h₀ : ∀ i, 0 ≤ a i) (hc : ∀ i, a (i+1)^2 ≤ a i * a (i+2))
    (hb : ∀ i, a i ≤ C * Real.exp (-(i:ℝ) * r)) (j : ℕ) :
    a j ≤ a 0 * Real.exp (-(j:ℝ) * r) := by
  let f (i : ℕ) := a i * Real.exp (i * r)
  have hp (i : ℕ) : 0 ≤ f i := mul_nonneg (h₀ _) (Real.exp_pos _).le
  have h (i : ℕ) : f (i+1)^2 ≤ f i * f (i+2) := by
    unfold f
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)).trans_eq ?_
    rw [mul_mul_mul_comm (a i) (Real.exp _), ← Real.exp_add, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have ha : Antitone f := by
    apply seq_antitone
    · intro i
      have hh : (2 * f (i+1))^2 ≤ (f i + f (i+2))^2 := by
        nlinarith only [h i, sq_nonneg (f i - f (i+2))]
      linarith only [le_of_sq_le_sq hh (add_nonneg (hp i) (hp (i+2)))]
    · refine ⟨C, fun i => ?_⟩
      simpa only [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        using mul_le_mul_of_nonneg_right (hb i) (Real.exp_pos (i*r)).le
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa only [f, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] using ha (Nat.zero_le j)

theorem Track.decay (hp : Track n A p) (hr : IsReflectionPositiveState ν.toMeasure)
    (hc : Continuous F) (hf : Local A F) {r C : ℝ}
    (hb : ∀ j : ℕ, echo ν n (p j) F ≤ C * Real.exp (-(j:ℝ) * r)) (j : ℕ) :
    echo ν n (p j) F ≤ echo ν n (p 0) F * Real.exp (-(j:ℝ) * r) :=
  normalize (hp.nonneg hr hc hf) (hp.logConvex hr hc hf) hb j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
