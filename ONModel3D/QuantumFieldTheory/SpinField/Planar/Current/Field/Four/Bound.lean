module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Insert

/-! Cut the single field path at four marked contacts. Reinstating
alternating double charges and retaining just the indicated partners
bounds each ordering by an ordinary neutral Fourier coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge StatisticalMechanics
open Susceptibility.Average
open PhaseDiagram.XY (evaluation)
open PhaseDiagram.XY.Current (monomial_mul monomial_single)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

theorem line_tag (x y : V) (p n : Option V → ℕ) :
    line R.base x y (tag R p n) ≤ tag R (p + token (some x)) (n + token (some y)) := by
  rw [extract]
  refine le_add_of_le_of_nonneg ?_
    (route_nonneg R.base (half_nonneg R) (tag_nonneg R _ _) x)
  refine le_trans ?_ (Finset.single_le_sum
    (fun z _ => smul_nonneg (Nat.cast_nonneg _)
      (line_nonneg _ (tag_nonneg R _ _) _ _)) (Finset.mem_univ y))
  rw [add_tsub_cancel_right,Pi.add_apply,token,Pi.single_eq_same]
  have ht : (1:ℝ) ≤ ((n (some y) + 1:ℕ):ℝ) := by simp
  exact (one_smul ℝ _).ge.trans (smul_le_smul_of_nonneg_right ht
    (line_nonneg _ (tag_nonneg R _ _) _ _))


theorem ordered_le (a b c d : V) :
    four R a b c d (partition R) ≤
      tag R (token (some a) + token (some a) + (token (some c) + token (some c)))
        (token (some b) + token (some b) + (token (some d) + token (some d))) := by
  have h₁ : endAt R a (endAt R d (partition R)) ≤ tag R (token (some a)) (token (some d)) := by
    rw [pair]
    exact le_add_of_nonneg_left (line_nonneg _ (partition_nonneg R) _ _)
  have h₂ := (line_mono R c d h₁).trans (line_tag R c d _ _)
  have h₃ := (line_mono R c b h₂).trans (line_tag R c b _ _)
  rw [line_symm R.base c b] at h₃
  refine ((line_mono R a b h₃).trans (line_tag R a b _ _)).trans_eq ?_
  congr 1 <;> abel

def quartic (a b c d : V) : ℝ :=
  R.read ((evaluation a ^ 2 * evaluation c ^ 2) / (evaluation b ^ 2 * evaluation d ^ 2))

theorem four_bound (a b c d : V) :
    four R a b c d (partition R) full ≤ R.Z 1 * quartic R a b c d := by
  refine (ordered_le R a b c d full).trans_eq ?_
  change tag R _ _ full = _
  rw [tag_full,Sector.residual_one]
  simp only [token,monomial_mul,monomial_single,pow_one,← sq]
  refine congrArg (R.Z 1 * ·) (Ghost.read R _ _ fun z => ?_)
  change ((z (some a)^2 * z (some c)^2) / (z (some b)^2 * z (some d)^2)) =
    ((z (some a)/z none)^2 * (z (some c)/z none)^2) /
      ((z (some b)/z none)^2 * (z (some d)/z none)^2)
  rw [div_pow,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
