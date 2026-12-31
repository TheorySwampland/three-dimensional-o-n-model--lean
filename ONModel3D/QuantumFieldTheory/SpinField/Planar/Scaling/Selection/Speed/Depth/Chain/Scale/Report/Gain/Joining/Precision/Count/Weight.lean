module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass a uniform exponentially weighted bound on individual
supports to the summed mesh budget. The weight uses the number
of sites beyond the first, so singleton terms have no penalty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count

open Finset Real
open scoped Classical

variable {H a β D : ℝ} {S : Finset (Finset Site)} {w : Finset Site → ℝ}

def fee (H β : ℝ) := 2 * constant H * exp β

theorem fee_pos (H β : ℝ) : 0 < fee H β :=
  mul_pos (mul_pos zero_lt_two (zero_lt_one.trans_le (one_le_constant H))) (exp_pos _)

theorem weighted (hs : ∀ V ∈ S, Connected H V)
    (hD : 0 ≤ D) (ha : constant H * exp (β-a) ≤ 1/2)
    (hw : ∀ V ∈ S, w V * exp (a*(V.card-1:ℕ)) ≤ D) (x : Site) :
    ∑ V ∈ S with x ∈ V, w V * exp (β*V.card) ≤ fee H β*D := by
  refine le_trans (sum_root (x := x) (H := H) (u := exp (β-a)) (D := exp β*D)
    (fun V hv => ⟨(mem_filter.mp hv).2,hs _ (mem_filter.mp hv).1⟩)
    (mul_nonneg (exp_pos _).le hD) (exp_pos _).le ha ?_) ?_
  · intro V hv
    have hV := (mem_filter.mp hv).1
    have he : (V.card:ℝ) = 1 + ((V.card-1:ℕ):ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le (card_pos.mpr (hs V hV).1)).symm
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw V hV) (exp_pos β).le) (pow_nonneg (exp_pos _).le _))
    rw [← exp_natCast_mul,show exp β*(w V * exp (a*(V.card-1:ℕ))) =
      w V * (exp β * exp (a*(V.card-1:ℕ))) by ring,mul_assoc,← exp_add,← exp_add]
    apply le_of_eq
    congr 2
    calc
      β*(V.card:ℝ) = β*(1+((V.card-1:ℕ):ℝ)) := congrArg (β * ·) he
      _ = _ := by ring
  · exact le_of_eq (by unfold fee; ring)

theorem mesh {b δ : ℝ} {M : ℕ} {d : ℕ → ℝ} (hd : Fast.Priced d b M δ)
    (hb : 2 ≤ b) (hm : 0 < M) (hδ : 0 ≤ δ) (i j : ℕ)
    (hs : ∀ V ∈ S, Connected H V) (hn : 0 ≤ d (i+j)) (ha : constant H * exp (2-a) ≤ 1/2)
    (hw : ∀ V ∈ S, w V * exp (a*(V.card-1:ℕ)) ≤ d (i+j)) (x : Site) :
    ∑ V ∈ S with x ∈ V, w V * exp (2*V.card) ≤
      schedule (fee H 2*δ) (((b^M)⁻¹)^i) j :=
  (weighted hs hn ha hw x).trans (hd.tail hb hm hδ (fee_pos H 2).le i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Count
end
