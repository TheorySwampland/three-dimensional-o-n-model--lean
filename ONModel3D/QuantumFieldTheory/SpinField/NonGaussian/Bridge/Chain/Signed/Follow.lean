module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Legs
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Linear

/-! Follow one ordinary leg to the first opposite leg on which it closes. Removing its path leaves the same reading with both legs deleted, and a double mark is resolved by following its two legs in turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory Sector
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {f : I → ℝ} {A B : List (I → ℝ)} {p n : I → ℕ} {F : (I → ℝ) → ℝ}

/-- An unnormalized real reading of the remaining radii. -/
def lift (F : (I → ℝ) → ℝ) : Reading I := fun r => Z g r * ENNReal.ofReal (F r)

omit [DecidableEq I] in
theorem measurable_lift (hF : Continuous F) : Measurable (lift g F) :=
  (measurable_Z g).mul hF.measurable.ennreal_ofReal

/-- The unnormalized reading with positive legs p and negative legs n. -/
def seen (p n : I → ℕ) : Reading I := lift g fun r => residual g r p n

omit [DecidableEq I] in
theorem measurable_seen (p n : I → ℕ) : Measurable (seen g p n) :=
  measurable_lift g (continuous_residual g p n)

omit [DecidableEq I] in
theorem seen_comm (p n : I → ℕ) : seen g p n = seen g n p :=
  funext fun r => by rw [seen,lift,residual_comm];rfl

omit [DecidableEq I] in
theorem seen_zero : seen g 0 0 = Z g :=
  funext fun r => by rw [seen,lift,residual_zero,ENNReal.ofReal_one,mul_one]

theorem law_act (hq : 0 ≤ q) (a b : I) (hc : Continuous F) (hn : ∀ r, 0 ≤ F r) :
    act (bare g a b) (lift g F) q =
      Z g q * ENNReal.ofReal (∫ t, F (t 0) ∂Marked.law g q a b) := by
  rw [Probe.bare_end g q a b (measurable_lift g hc),
    ofReal_integral_eq_lintegral_ofReal (integrable_end g hq a b hc) (.of_forall fun _ => hn _),
    Marked.law_eval g q a b (f := fun t => ENNReal.ofReal (F (t 0)))
      (hc.measurable.comp (measurable_pi_apply 0)).ennreal_ofReal]
  exact (ENNReal.mul_div_cancel (Z_pos g q).ne' (Z_top g q)).symm

/-- A positive leg at c closes on one of the negative legs, with multiplicity. -/
theorem follow (hq : 0 ≤ q) (c : I) (p n : I → ℕ) :
    seen g (p + Pi.single c 1) n q =
      ∑ b, (n b : ℝ≥0∞) * act (bare g c b) (seen g p (n - Pi.single b 1)) q := by
  have hn (b : I) : 0 ≤ ∫ t, residual g (t 0) p (n - Pi.single b 1) ∂Marked.law g q c b :=
    integral_nonneg fun _ => residual_nonneg ..
  rw [seen,lift,extract g hq c p n,ENNReal.ofReal_sum_of_nonneg
    (fun b _ => mul_nonneg (Nat.cast_nonneg _) (hn b)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [seen,law_act g hq c b (continuous_residual ..) (fun _ => residual_nonneg ..),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_left_comm]

/-- A negative leg is followed in the same way to the positive legs. -/
theorem follow_negative (hq : 0 ≤ q) (c : I) (p n : I → ℕ) :
    seen g p (n + Pi.single c 1) q =
      ∑ b, (p b : ℝ≥0∞) * act (bare g c b) (seen g (p - Pi.single b 1) n) q := by
  rw [seen_comm,follow g hq]
  exact Finset.sum_congr rfl fun b _ => by rw [seen_comm]

/-- Both legs of a positive double mark are followed in turn. -/
theorem follow_double (hq : 0 ≤ q) (x : I) (p n : I → ℕ) :
    seen g (p + Occupation.double x) n q =
      ∑ b, ∑ d, (n b * (n - Pi.single b 1 : I → ℕ) d : ℕ) * act (bare g x b)
        (act (bare g x d) (seen g p (n - Pi.single b 1 - Pi.single d 1))) q := by
  have he : p + Occupation.double x = p + Pi.single x 1 + Pi.single x 1 := (add_assoc _ _ _).symm
  rw [he,follow g hq]
  refine Finset.sum_congr rfl fun b _ => ?_
  let H (d : I) : Reading I := act (bare g x d) (seen g p (n - Pi.single b 1 - Pi.single d 1))
  have hm (d : I) : Measurable (H d) := measurable_act _ (measurable_seen ..)
  let K (d : I) : Reading I := fun r => (((n - Pi.single b 1 : I → ℕ) d : ℕ) : ℝ≥0∞) * H d r
  have hk : act (bare g x b) (seen g (p + Pi.single x 1) (n - Pi.single b 1)) q =
      ∑ d, act (bare g x b) (K d) q :=
    (Marks.congr _ hq fun r hr _ => follow g hr x p (n - Pi.single b 1)).trans
      (Marks.act_sum _ Finset.univ (f := K) (fun d _ => (hm d).const_mul _) q)
  rw [hk,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by
    rw [act_scale _ (hm d),Nat.cast_mul,mul_assoc]

/-- Both legs of a negative double mark are followed in turn. -/
theorem follow_double_negative (hq : 0 ≤ q) (x : I) (p n : I → ℕ) :
    seen g p (n + Occupation.double x) q =
      ∑ b, ∑ d, (p b * (p - Pi.single b 1 : I → ℕ) d : ℕ) * act (bare g x b)
        (act (bare g x d) (seen g (p - Pi.single b 1 - Pi.single d 1) n)) q := by
  rw [seen_comm,follow_double g hq]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by rw [seen_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
