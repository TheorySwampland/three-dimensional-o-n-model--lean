module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Coefficient
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform base for the per-leg exponential, chosen before the
coefficient order. The single-leg moment budget is paid only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries Real

namespace Table

variable {t : Table} {k : ℕ} {B W : ℝ}

theorem term_zero (t : Table) :
    t.term 0 = ∑ x ∈ t.atoms, t.q x * ∏ i ∈ t.legs, coeff 0 (t.leg x i).f := by
  refine sum_congr rfl fun x hx => ?_
  simp only [coeff_zero_eq_constantCoeff, map_mul, map_prod,
    show constantCoeff (t.density x) = 1 from
      (coeff_zero_eq_constantCoeff_apply _).symm.trans (t.normalized x hx), one_mul]

/-- Mixed forecasts with the relative joint density as one extra
factor. The bound on the base B is independent of k. -/
theorem coarse (hb : 1 ≤ B) (hw : 0 ≤ W)
    (hs : Subword t.atoms t.q t.legs (fun x i => |coeff 0 (t.leg x i).f|) B)
    (hm : t.moment k 1 (4*k) ≤ W^4) :
    |t.term k| ≤ W * (2*B)^(t.legs.card+1) := by
  have hc : Refine.Control t.atoms t.q k t.legs.insertNone t.source (t.size k 1) B W := by
    refine ⟨t.q_nonneg, hb, hw, ?_, fun x _ => t.one_le_size _ _ x, ?_, hm⟩
    · intro u hu
      refine le_trans ?_ (t.subword hb hs u hu)
      exact le_of_eq (sum_congr rfl fun x hx => by
        simp only [← realNorm_eq, t.baseline_eq x hx])
    · intro x _ i hi
      simpa only [realNorm_eq] using t.positive le_rfl k x i hi
  have he : ∑ x ∈ t.atoms, t.q x * testNorm k 1 (1:Direction)^4 ≤ (1:ℝ)^4 := by
    simpa only [test_one, one_pow, mul_one] using hs.mass
  have ht := hc.bound (fun _ => 1) zero_le_one he
  simpa only [Refine.value, prod_insertNone, source, Option.elim, term, one_mul,
    card_insertNone] using ht

theorem coarse_of_individual (hb : 1 ≤ B) (hw : 0 ≤ W)
    (hs : Subword t.atoms t.q t.legs (fun x i => |coeff 0 (t.leg x i).f|) B)
    {K : ℝ} (hi : ∀ j ∈ range (k+1), t.Individual 1 j (4*k) K)
    (hK : ((t.legs.card+1:ℝ) * (48 * (k+1:ℝ)))^(4*k+1) * K ≤ W^4) :
    |t.term k| ≤ W * (2*B)^(t.legs.card+1) :=
  coarse hb hw hs ((t.moment_le hi).trans hK)

end Table

namespace Refine

variable {Ω I : Type} [DecidableEq I] {s : Finset Ω} {u : Finset I} {k : ℕ}
    {q A : Ω → ℝ} {f g : Ω → I → Direction} {B W δ c J : ℝ} {ρ σ : Ω → Direction}

/-- A fixed positive exponent of decay survives the single high-moment
budget. The number of raw marks does not occur in that budget. -/
theorem Adjacent.exponential (h : Adjacent s q k u ρ σ f g A B W δ)
    (hδ : δ ≤ exp (-2*c*J)) (hw : W ≤ exp (c*J)) :
    |value s q k ρ u f - value s q k σ u g| ≤ (4*B)^u.card * exp (-c*J) := by
  have h₀ := h.mixed ∅ (empty_subset _)
  have hb := zero_le_one.trans h₀.base
  rw [mul_comm]
  refine h.uniform.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (mul_le_mul hδ hw h₀.cost (exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

end Refine
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
