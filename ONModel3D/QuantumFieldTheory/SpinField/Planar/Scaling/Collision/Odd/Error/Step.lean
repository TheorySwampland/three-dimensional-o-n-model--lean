module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Error.Limit

/-! Propagate the two errors through one shell. The single leg sees a
link close to one, whereas the triple retains its actual coefficient.
Both updates use the same majorant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

theorem single_product {R h L a b E : ℝ} {k : ℕ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hL : |L| ≤ R) (ha : |a-1| ≤ h) (hb : |b-L*(1-h)^k| ≤ E) :
    |a*b-L*(1-h)^k| ≤ 2*E + h*R := by
  have hA : |a| ≤ 2 := by
    rw [abs_le] at ha ⊢
    constructor <;> linarith only [ha.1,ha.2,h1]
  have hT : |L*(1-h)^k| ≤ R := by
    have ht := sub_nonneg.mpr h1
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht k)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht (sub_le_self 1 h0))).trans hL
  rw [show a*b-L*(1-h)^k = a*(b-L*(1-h)^k) + (a-1)*(L*(1-h)^k) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hA hb (abs_nonneg _) (by norm_num))
    (mul_le_mul ha hT (abs_nonneg _) h0)

private theorem step_bound {R K h D D' F U V c : ℝ} {k : ℕ}
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hR : 0 ≤ R) (hK : 0 ≤ K) (hs : c ≤ 2097152)
    (ha : |D'-(D-h*F)| ≤ K*h^2) (hb : |D-U| ≤ error (K+R) h k)
    (hc : |F-V| ≤ c*error (K+R) h k + h*R) :
    |D'-(U-h*V)| ≤ error (K+R) h (k+1) := by
  have he := error_nonneg (add_nonneg hK hR) hh.1 k
  have hf := hc.trans (add_le_add (mul_le_mul_of_nonneg_right hs he) le_rfl)
  calc
    _ = |(D'-(D-h*F)) + ((D-U)-h*(F-V))| := by congr 1; ring
    _ ≤ |D'-(D-h*F)| + (|D-U| + |h*(F-V)|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ K*h^2 + (error (K+R) h k + h*(2097152*error (K+R) h k + h*R)) := by
      rw [abs_mul,abs_of_nonneg hh.1]
      exact add_le_add ha (add_le_add hb (mul_le_mul_of_nonneg_left hf hh.1))
    _ = _ := by rw [error]; ring

theorem single_step {R K h L D D' F : ℝ} {k : ℕ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (ha : |D'-(D-h*F)| ≤ K*h^2) (hb : |D-L*(1-h)^k| ≤ error (K+R) h k)
    (hc : |F-L*(1-h)^k| ≤ 2*error (K+R) h k + h*R) :
    |D'-L*(1-h)^(k+1)| ≤ error (K+R) h (k+1) := by
  rw [show L*(1-h)^(k+1) = L*(1-h)^k - h*(L*(1-h)^k) by rw [pow_succ]; ring]
  exact step_bound ⟨h0,h1⟩ hR hK (by norm_num : (2:ℝ) ≤ 2097152) ha hb hc

theorem triple_step {R K h L D D' F G J F₀ : ℝ} {k : ℕ}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (ha : |D'-(D-h*F)| ≤ K*h^2) (hb : |D-(F₀-L*J)| ≤ error (K+R) h k)
    (hc : |F-G*(L*(1-h)^k)| ≤ 2097152*error (K+R) h k) :
    |D'-(F₀-L*(J+h*G*(1-h)^k))| ≤ error (K+R) h (k+1) := by
  rw [show F₀-L*(J+h*G*(1-h)^k) = (F₀-L*J)-h*(G*(L*(1-h)^k)) by ring]
  exact step_bound ⟨h0,h1⟩ hR hK le_rfl ha hb
    (hc.trans (le_add_of_nonneg_right (mul_nonneg h0 hR)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
