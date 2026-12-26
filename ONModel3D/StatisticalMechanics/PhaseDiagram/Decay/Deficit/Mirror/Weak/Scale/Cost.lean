module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Edge

/-! The first part of the history pays the ordinary price of the separated sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

variable [Fintype ι] {d : ℕ}

def fee (P : Param) (X : ℝ) := allowance P X ^ P.ρ * (P.M:ℝ)^51

namespace Range
variable (h : Range P W X J)
include h

theorem history (hp : P.Fits) (hM : 15 ≤ (P.M:ℝ)) (hm : 2 ≤ Fintype.card ι)
    (hm' : (Fintype.card ι:ℝ) ≤ P.M) (hρ : P.ρ ≤ 1.0001)
    (hc : Marks x P.L (W*step X) d) (hy : Merge.Aligned (first P J W) x y (Price.sides A))
    (hw : Merge.Wide P.M J y (whole ι))
    (hr : Reach (switched P W J x A) 0 P.J (initial (whole ι)) t s) :
    cost P.M P.L P.ρ P.ε P.J t s * bonus X^d ≤ fee P X ^ Fintype.card ι * Merge.price W y := by
  obtain ⟨u,hu,hs,he⟩ := first_history hy whole_none hr
  have ht : t ≤ P.J := by
    cases hr with
    | start => exact Nat.zero_le _
    | step _ hl _ => exact hl.le
    | next _ hl _ => exact hl
  have hw' := Merge.charge hM hm' (zero_le_one.trans h.power) hρ h.width h.small
    (whole_family hm) whole_none whole_cover hw (s := u) (t := min t J) hu
  have hh := h.time_price ht (time_le hu) hs (h.save_card hp hc hr)
  have hm₁ := h.positive
  have ha := (zero_le_one.trans (bonus_one h.ratio.le)).trans h.bonus_ratio
  have hl := hp.L
  unfold cost
  rw [mul_right_comm]
  refine (mul_le_mul hh (h.edges (whole_family hm) hr he) (prod_nonneg fun _ _ => by positivity)
    (by positivity)).trans ?_
  refine le_trans ?_ (show ((allowance P X ^ P.ρ)^Fintype.card ι * (P.M:ℝ)^Fintype.card ι) *
      ((P.M:ℝ)^(50 * Fintype.card ι) * Merge.price W y) ≤ _ from le_of_eq ?_)
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw' (by positivity))
    unfold cost lag
    ring
  rw [fee,mul_pow,← pow_mul,show 51 * Fintype.card ι = Fintype.card ι + 50 * Fintype.card ι by omega,
    pow_add]
  ring

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
