module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Price

/-! Summing over nearby marked locations and moving lattice
centers. The multiplicity attached to a single mark is the
cardinality of the offset cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Qualification Axis
open IntegerCharge.Growth.History (State)

@[expose] noncomputable def stack (ν : State) (V : Annulus) (N j t s δ : ℕ) (R : ℝ) :=
  ∑ z ∈ centers V j, ∑ x ∈ around z (10*t), ∑ y ∈ around z (10*t),
    accepted ν V N j s δ R z x y

@[expose] noncomputable def coefficient (V : Annulus) (U : ℝ) :=
  (2 * (↑(V.C+1 : ℕ) : ℝ) + 1)^3 + 2 * (1+2*U)

variable {ν : State} {V : Annulus} {N j s δ t : ℕ} {R U ε : ℝ} {f : Site → ℝ}

private theorem sum_one (z : Site) (t : ℕ) (b ε : ℝ) (f : Site → ℝ) :
    (∑ x ∈ around z t, ∑ y ∈ around z t, (ε*b^2 + (f x + f y)*b)) =
      ((box t).card : ℝ)^2 * (ε*b^2) +
        2*((box t).card : ℝ)*b * ∑ x ∈ around z t, f x := by
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,around_card]
  ring

private theorem sum_all (V : Annulus) (hj : t ≤ 2^j)
    {b : ℝ} (hb : 0 ≤ b) (ε : ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ z ∈ centers V j, ∑ x ∈ around z t, ∑ y ∈ around z t,
      (ε*b^2 + (f x + f y)*b)) ≤
      ((box t).card : ℝ)^2 *
        (((centers V j).card : ℝ) * (ε*b^2) + 2*b * ∑ x ∈ region V j, f x) := by
  simp_rw [sum_one]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left (center_sum V hj hf)
    (by positivity : 0 ≤ 2*((box t).card : ℝ)*b)
  exact (add_le_add_right hh _).trans_eq (by ring)

private theorem score_sum (hν : IsFreeBoundaryState betaChi ν) (he : 0 ≤ ε)
    (hf : (∑ x ∈ region V j, f x) ≤ (1+2*U) * ε * clock ν j) :
    ((centers V j).card : ℝ) * (ε * amplitude ν (2^j)^2) +
      2 * amplitude ν (2^j) * ∑ x ∈ region V j, f x ≤
    coefficient V U * ε * volumeWeight ν j := by
  have hc : ((centers V j).card : ℝ) ≤
      (2 * (↑(V.C+1 : ℕ) : ℝ) + 1)^3 * ((2:ℝ)^j)^3 := by
    simpa only [centers,Nat.cast_pow,Nat.cast_two] using
      cube_upper (V.C+1) (t := 2^j) (one_le_pow₀ one_le_two)
  have hp := amplitude_pos hν (2^j)
  rw [weight_eq hν]
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_left hf (by positivity))).trans_eq ?_
  unfold clock coefficient
  ring

theorem stack_upper (hν : IsFreeBoundaryState betaChi ν) (he : 0 ≤ ε)
    (hj : 10*t ≤ 2^j) (hf : ∀ x, 0 ≤ f x)
    (hf' : (∑ x ∈ region V j, f x) ≤ (1+2*U) * ε * clock ν j)
    (h : ∀ z ∈ centers V j, ∀ x ∈ around z (10*t), ∀ y ∈ around z (10*t),
        accepted ν V N j s δ R z x y ≤
          ε * amplitude ν (2^j)^2 + (f x + f y) * amplitude ν (2^j)) :
    stack ν V N j t s δ R ≤ ((box (10*t)).card : ℝ)^2 *
      (coefficient V U * ε * volumeWeight ν j) :=
  (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum (h z hz x hx)).trans
    ((sum_all V hj (amplitude_pos hν _).le ε hf).trans
      (mul_le_mul_of_nonneg_left (score_sum hν he hf') (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
