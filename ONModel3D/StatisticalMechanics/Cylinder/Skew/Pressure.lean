module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Heat
import Mathlib.Tactic

/-! Convert cubical pressure errors into a uniform diagonal excess at all comparable times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

variable {β P₀ c ε : ℝ}

def Input (N : ℕ+) (β P : ℝ) : Prop :=
  (∀ᶠ L : ℕ+ in Shape.widths, (L.val : ℝ)^3 * P ≤
    Real.log (Spectral.partition N L β L.val)) ∧
  Tendsto (fun L : ℕ+ => (Real.log (Spectral.partition N L β L.val) -
    (L.val : ℝ)^3 * P) / L.val) Shape.widths (𝓝 0)

theorem error {s L p : ℝ} (he : 0 < ε) (hc : 0 < c) (hs : 0 < s) (hL : 0 < L)
    (hpL : p ≤ L) (hcs : c*L ≤ 2*s) :
    2*(p*L*L) * (ε*c^2/8*s) ≤ s^3*(ε*L) := by
  calc
    _ = ε * p * s * (c*L)^2 / 4 := by ring
    _ ≤ ε * L * s * (2*s)^2 / 4 := by gcongr
    _ = _ := by ring

theorem estimate {s L p X Y Z : ℝ} (he : 0 < ε) (hc : 0 < c) (hs : 0 < s) (hL : 0 < L)
    (hp : 0 ≤ p) (hpL : p ≤ L) (hcs : c*L ≤ 2*s)
    (hx : s^3 * X ≤ 2*(p*L*L)*Y) (hy : Y ≤ s^3 * P₀ + ε*c^2/8*s) (hz : L^3 * P₀ ≤ Z) :
    X ≤ ε*L + (2*p/L) * Z := by
  apply le_of_mul_le_mul_left _ (pow_pos hs 3)
  calc
    _ ≤ 2*(p*L*L)*Y := hx
    _ ≤ 2*(p*L*L)*(s^3 * P₀ + ε*c^2/8*s) := by gcongr
    _ = 2*(p*L*L)*(ε*c^2/8*s) + s^3*((2*p/L)*(L^3*P₀)) := by
      field_simp
      ring
    _ ≤ s^3*(ε * L) + s^3*((2*p/L)*Z) := by
      exact add_le_add (error he hc hs hL hpL hcs)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity))
    _ = _ := by rw [mul_add]

theorem comparison {R : ℕ+} (hβ : 0 ≤ β) (he : 0 < ε) (hc : 0 < c)
    (her : Even R.val) (hel : Even L.val) (hk : R.val ≤ k) (hkl : k ≤ L.val)
    (hcs : c * L.val ≤ 2 * (R.val:ℝ))
    (hd : Cyclic.heat N R β R.val ≤ Spectral.partition N R β R.val ^ 2)
    (hy : (Real.log (Spectral.partition N R β R.val) - (R.val:ℝ)^3 * P₀) / R.val ≤ ε*c^2/8)
    (hz : (L.val:ℝ)^3 * P₀ ≤ Real.log (Spectral.partition N L β L.val)) :
    Cyclic.heat N L β k ≤ Real.exp (ε * L.val) *
      Spectral.partition N L β L.val ^ ((2 * (k : ℝ)) / L.val) := by
  have hr := R.pos
  have h₂ : 2 ≤ R.val := by obtain ⟨i,hi⟩ := her; omega
  have hl := Periodic.partition_pos N L hβ (h₂.trans (hk.trans hkl))
  have hr' : (0:ℝ) < R.val := by exact_mod_cast R.pos
  have hl' : (0:ℝ) < L.val := by exact_mod_cast L.pos
  rcases lt_or_ge 0 (Cyclic.heat N L β k) with ht | ht
  · rw [← Real.log_le_log_iff ht (by positivity), Real.log_mul (Real.exp_pos _).ne'
      (Real.rpow_pos_of_pos hl _).ne', Real.log_exp, Real.log_rpow hl]
    refine estimate (Y := Real.log (Spectral.partition N R β R.val)) he hc hr' hl' (Nat.cast_nonneg k) (by exact_mod_cast hkl) hcs ?_ ?_ hz
    · have ha := Real.log_le_log (pow_pos ht _) (heat_power hk (hk.trans hkl) her hel hd)
      rw [Real.log_pow, Real.log_pow] at ha
      push_cast at ha
      exact ha
    · exact (sub_le_iff_le_add'.mp ((div_le_iff₀ hr').mp hy))
  exact ht.trans (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
