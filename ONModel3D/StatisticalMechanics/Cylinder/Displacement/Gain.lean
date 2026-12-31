module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Clipped

/-! One iteration saves a factor of the deletion radius. Only the first
term depends on the cut. The remaining terms are controlled by taking
a sufficiently high power in the posterior bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

variable {x r a l D X h : ℝ}

def size (x : ℝ) := x^4

def price (x r : ℝ) (m : ℕ) := (size x)^2 / r^m

def coefficient (D : ℝ) := 2 * (2*D * Real.exp D / Real.exp (-D) + 1)

theorem main_term (hl : 0 < l) (ha : 0 < a) (hh : 0 < h) (hr : 1 ≤ r)
    (hX : 0 < X) (hk : (4*D)^2/a^3 ≤ r) (hf : r^100 ≤ h*l^2) :
    (2*D * Real.sqrt (X/(h*(a*l)^3))) * (r^20 * Real.sqrt (l*X)) ≤ X/(2*r) := by
  have hr' := zero_lt_one.trans_le hr
  have h₁ : (4*D)^2*r^42 ≤ a^3*(h*l^2) := by
    rw [div_le_iff₀ (by positivity),mul_comm r (a^3)] at hk
    refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ r^42)).trans ?_
    rw [mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hr (show 43 ≤ 100 by decide)).trans hf) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow (r^20),Real.sq_sqrt (by positivity)]
  calc
    _ = (X/(2*r))^2 * ((4*D)^2*r^42 / (a^3*(h*l^2))) := by field_simp; ring
    _ ≤ (X/(2*r))^2 := mul_le_of_le_one_right (sq_nonneg _)
      ((div_le_one (by positivity)).mpr h₁)

theorem remainder (m : ℕ) (hr : 1 ≤ r) (hx : r ≤ x) (hc : 2*coefficient D ≤ x) :
    coefficient D * (size x)^4 * (1/x^(m+20)) ≤ price x r m / (2*r) := by
  have hr' := zero_lt_one.trans_le hr
  have hx' := hr'.trans_le hx
  have hx₀ := hr.trans hx
  have hf : 2*coefficient D * r^(m+1) * x^8 ≤ x^(m+20) := by
    refine ((mul_le_mul_of_nonneg_right
      (mul_le_mul hc (pow_le_pow_left₀ hr'.le hx _) (by positivity) hx'.le)
        (by positivity : 0 ≤ x^8))).trans ?_
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ hx₀ (by omega)
  unfold price size
  rw [← mul_div_assoc, mul_one]
  field_simp
  linarith only [show 2*coefficient D * (r^m*r) * x^8 ≤ x^(m+20) by rwa [pow_succ] at hf]

theorem update_price (m : ℕ) (hl : 0 < l) (ha : 0 < a) (hh : 0 < h) (hr : 1 ≤ r)
    (hx : r ≤ x) (hc : 2*coefficient D ≤ x)
    (hk : (4*D)^2/a^3 ≤ r) (hf : r^100 ≤ h*l^2) :
    let P := 2 * (size x * (size x * (1 / x^(m+20))))
    let X := price x r m
    update l r D (size x) P (X/(h*(a*l)^3)) X ≤ price x r (m+1) := by
  have hr' := zero_lt_one.trans_le hr
  have hx' := hr'.trans_le hx
  let X := price x r m
  let P := 2 * (size x * (size x * (1 / x^(m+20))))
  have hX : 0 < X := by unfold X price size; positivity
  have hR : size x * toll D (size x) P + size x * size x * P ≤ X / (2*r) := by
    refine le_trans (le_of_eq ?_) (remainder m hr hx hc)
    unfold P toll coefficient
    ring
  have hY : price x r (m+1) = X / (2*r) + X / (2*r) := by
    unfold X price
    rw [pow_succ]
    ring
  dsimp only
  unfold update
  rw [hY,add_right_comm]
  exact add_le_add hR (main_term hl ha hh hr hX hk hf)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
