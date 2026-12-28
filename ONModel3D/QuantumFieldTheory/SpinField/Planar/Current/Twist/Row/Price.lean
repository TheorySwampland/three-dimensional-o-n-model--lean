module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Entry

/-! Pay the single-root comparison at an actual entrance by the two
continuations of the positive-field line. One is restricted by its
endpoint and the other is the entire remaining line. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}
    {A B S : Finset V} {q : V → ℝ} {C δ D K m X h : ℝ} {x : V} {n : ℕ}

theorem price (hX : 0 < X) (hD : 0 ≤ D) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (h₁ : D * K * m * 2 ≤ C * h * X) (h₂ : D * K * m^2 * S.card ≤ δ * X)
    (hf : ∀ y, R.f y = h) (hu : ∀ y, R.moment y 1 ≤ m) (hq : Fresh S q)
    (ht : X * touch (hole R A) B n x q ≤
      K * m * ((hole R A).Z q * ∑ y ∈ S, response R.base q x y)) :
    D * touch (hole R A) B n x q ≤ C * mass R S x q + δ * R.M x q := by
  let G := ∑ y ∈ S, Imaginary.green R y x q
  have hg : 0 ≤ G := Finset.sum_nonneg fun y _ => green_nonneg R hq.1 x y
  have he : mass R S x q = h / 2 * G := by
    simp only [mass_eq, endpoint, hf, G, Finset.mul_sum]
  have ho : (hole R A).Z q * (∑ y ∈ S, response R.base q x y) ≤
      G + S.card * (m * R.M x q) := by
    rw [Finset.mul_sum]
    have hs := Finset.sum_le_sum (s := S) fun y _ => ordinary_cost R A hq.1 hq.2.1 x y (hu y)
    rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  rw [he]
  apply le_of_mul_le_mul_left _ hX
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left ho (mul_nonneg hK hm))) hD).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₁ hg, mul_le_mul_of_nonneg_right h₂ (R.M_nonneg x q)]

/-- Ratio-free form of the empty-box estimate, with constants separated
from the two small dimensionless parameters. -/
theorem bridge (hX : 0 < X) (hD : 0 ≤ D) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h₁ : D * K * m * 2 ≤ C * h * X) (h₂ : D * K * m^2 * S.card ≤ δ * X)
    (hf : ∀ y, R.f y = h) (hu : ∀ y, R.moment y 1 ≤ m)
    (hA : A ⊆ S) (hB : B ⊆ S) (hv : Real.exp (∑ y ∈ A, R.f y * R.moment y 1) ≤ D)
    (ht : ∀ y ∈ S, Edge R S y → ∀ r, Fresh S r → ∀ n,
      X * touch (hole R A) B n y r ≤ K * m *
        ((hole R A).Z r * ∑ v ∈ S, response R.base r y v)) (x : V) :
    hit R B x ≤ (∑ y ∈ S, due R x (1+C) y) + δ * hit R S x := by
  refine localize hC hδ hA hB (D := D) (fun r _ hr => ?_) (fun y hy he r hr n => ?_) x
  · exact (fill_Z R A hr).trans (mul_le_mul_of_nonneg_right hv ((hole R A).Z_pos r).le)
  exact price hX hD hK hm h₁ h₂ hf hu hr (ht y hy he r hr n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
