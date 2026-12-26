module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Slots

/-! Charge each site once in the last pass and average the extra factor in a successful visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Test

theorem sum_reserve (hV : V.Valid) (hD : D.Valid) (ω : Tape T R) :
    ∑ x, ∫ z, V.reserve ω D x z ∂D.law =
      (∑ x, ∫ z, V.baseCost ω D x z ∂D.law) +
        ∑ i, ∫ z, V.meanCost ω D i z ∂D.law := by
  rw [← integral_finsetSum _ fun x _ => (hV.tame_reserve hD ω x).integrable hD,
    ← integral_finsetSum _ fun x _ => (hV.tame_base hD ω x).integrable hD,
    ← integral_finsetSum _ fun i _ => (hV.tame_mean hD ω i).integrable hD,
    ← integral_add ((Tame.sum _ fun x _ => hV.tame_base hD ω x).integrable hD)
      ((Tame.sum _ fun i _ => hV.tame_mean hD ω i).integrable hD)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [reserve,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp

variable (V) (ω)

def payment (D : Data (Vertex T) C) (K : ℝ) (i : Slot T R) :=
  16 * K / V.price i ^ 2 * (if V.plan.bit ω i then ∫ z, V.jumpCost ω i z ∂D.law else 0)

variable {V ω}

omit [DecidableEq C] in
theorem sum_payment (hV : V.Valid) (D : Data (Vertex T) C) (K : ℝ) (i : Slot T R) :
    ∑ ω, pathMass V.plan.p ω * V.payment ω D K i =
    ∑ ω, pathMass V.plan.p ω * (16 * K / V.price i * ∫ z, V.jumpCost ω i z ∂D.law) := by
  unfold payment
  simp only [mul_left_comm (pathMass V.plan.p _) (16 * K / _), ← Finset.mul_sum]
  rw [sum_pathMass_of_flip V.plan i _ (fun ω => by
      simp only [jumpCost,(hV.stop_flip ω i).1,(hV.stop_flip ω i).2.2]),
    ← mul_assoc,show V.plan.p (stage i) = V.price i from rfl]
  have hp := hV.positive i
  field_simp

end Test

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
