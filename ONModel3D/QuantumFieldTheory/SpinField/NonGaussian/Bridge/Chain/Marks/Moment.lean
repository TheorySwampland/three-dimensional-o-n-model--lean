module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Dose

/-! Uniform moment control passes from a single chain to any fixed number. The marginal has the full prescribed family mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

variable {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ}

variable {W : J → I → ℝ} {V : I → ℝ}
def moment (g : Graph I E) (w : I → ℝ) (k : ℕ) (W : J → I → ℝ) (S : Finset J) :=
  ∫ r, total W S 1 r ∂ensemble g w k

omit [DecidableEq J] in
theorem moment_nonneg (g : Graph I E) (w : I → ℝ) (k : ℕ)
    (hW : 0 ≤ W) (S : Finset J) : 0 ≤ moment g w k W S :=
  integral_nonneg _ _ _ fun _ _ hr => total_nonneg hW _ hr

theorem moment_eq (g : Graph I E) (hw : 0 ≤ w) (k : ℕ)
    (hW : 0 ≤ W) (S : Finset J) :
    ENNReal.ofReal (moment g w k W S) =
      counted (mix g w w) (coeff W) k S (Z g) 1 / Z g 1 := by
  simpa only [mul_one,ENNReal.ofReal_one,moment] using
    cost_eq g hw k hW S (f := fun _ => 1) continuous_const (fun _ _ _ => zero_le_one)

theorem unit_cap (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (q : I → ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    act (mix g w w) (Z g) q ≤ Z g q := by
  simpa only [hv,ENNReal.ofReal_one,one_mul] using mix_cap g hw _ hq hu

theorem unit_family (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (k : ℕ) (hq : 0 ≤ q) (hu : q ≤ 1) : family g w k q ≤ 1 := by
  simpa only [hv,one_pow] using family_le g hw k hq hu

def powerTime (g : Graph I E) (w V : I → ℝ) (k m : ℕ) :=
  ∫ r, dose V 1 r ^ m ∂ensemble g w k

theorem powerTime_eq (g : Graph I E) (hw : 0 ≤ w) (hV : 0 ≤ V) (k m : ℕ) :
    ENNReal.ofReal (powerTime g w V k m) =
      many (mix g w w) (fun i => ENNReal.ofReal (V i)) k m (Z g) 1 / Z g 1 := by
  simpa only [moment,total,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    powerTime,many] using!
    moment_eq g hw k (W := fun _ : Fin m => V) (fun _ => hV) Finset.univ

theorem powerTime_bound (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (hV : 0 ≤ V) (k m : ℕ) :
    powerTime g w V k m ≤ (2^m * 2)^k * (1 + powerTime g w V 1 m) := by
  have he := many_bound (fun i => ENNReal.ofReal (V i)) k m (measurable_Z g)
    (unit_cap g hw hv) zero_le_one le_rfl
  have hp : 0 ≤ powerTime g w V 1 m :=
    integral_nonneg _ _ _ fun _ _ hr => pow_nonneg (dose_nonneg hV hr) _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),powerTime_eq g hw hV,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add zero_le_one hp,
    ENNReal.ofReal_one,powerTime_eq g hw hV,ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  have hh := ENNReal.div_le_div_right he (Z g 1)
  rwa [mul_div_assoc,ENNReal.add_div,ENNReal.div_self (Z_pos g 1).ne' (Z_top g 1)] at hh

omit [Fintype I] in
theorem iterate_plus (b : Kernel I) (k m : ℕ) (F : Reading I) :
    iterate b (k+m) F = iterate b k (iterate b m F) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => rw [Nat.succ_add,iterate,ih];rfl

theorem marginal (g : Graph I E) (hw : 0 ≤ w) (k m : ℕ) :
    (∫ r, family g w m r ∂ensemble g w k) = family g w (k+m) 1 := by
  have hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ family g w m r :=
    fun r _ _ => family_nonneg g hw _ r
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg g w k hn) (family_nonneg g hw ..),
    integral_eq g hw _ (continuous_family g w m) hn,
    ← iterate_div g hw (k+m) zero_le_one le_rfl,iterate_plus]
  exact congrArg (· / Z g 1) (iterate_congr _ _ zero_le_one fun r hr hu =>
    (iterate_eq g hw m hr hu).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
