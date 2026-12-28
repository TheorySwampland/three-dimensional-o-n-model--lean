module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Ratio

/-!
# A second comparison controls the weighted variation

The inverse factor restores the internal cut. Comparing its two
expectations gives a lower bound on the expected marginal ratio
after cutting, with no loss depending on the number of cut bonds.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I} {d : ℝ}

def deficit (S : Finset I) (W V : Table I) (d : ℝ) (z : I → Circle) :=
  1 + 2 * d - ratio S W V z

theorem continuous_deficit (S : Finset I) (hw : Positive W) (hv : Positive V) (d : ℝ) :
    Continuous (deficit S W V d) :=
  continuous_const.sub (ratio_positive hw hv S).cont

theorem reads_deficit (S : Finset I) (W V : Table I) (d : ℝ) :
    Reads (deficit S W V d) S :=
  fun z w h => congrArg (1 + 2 * d - ·) (ratio_reads S W V z w h)

theorem variation (hv : Positive V) (hd : 0 ≤ d)
    (hm : ∀ z, marginal S W z ≤ (1 + d) * marginal S V z) (z : I → Circle) :
    |ratio S W V z - 1| ≤ deficit S W V d z := by
  have hle : ratio S W V z ≤ 1 + d := (div_le_iff₀ ((hv.margin S).pos z)).mpr (hm z)
  unfold deficit
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq I] in
private theorem lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (h : a⁻¹ ≤ (1 + d) * b⁻¹) : 1 - d ≤ a / b := by
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ ha hb, one_mul] at h
  have hp : 0 < 1 + d := by positivity
  refine le_trans (b := 1 / (1 + d)) ?_ ((div_le_div_iff₀ hp hb).mpr ?_)
  · rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg d]
  · simpa only [one_mul, mul_comm a] using h

theorem expected_deficit {W' V' : Table I}
    (hw : Positive W) (hv : Positive V) (hg : Positive G)
    (hw' : Positive W') (hv' : Positive V') (he : ∀ z, W' z = G z * W z)
    (he' : ∀ z, V' z = G z * V z)
    (hshift : average W G = average V (fun z => ratio S W V z * G z))
    (hd : 0 ≤ d) (hr : Reads G O)
    (hm : ∀ z, marginal O W' z ≤ (1 + d) * marginal O V' z) :
    average V' (deficit S W V d) ≤ 3 * d := by
  have hi := avg_le hw'.cont hv'.cont hm (hg.cont.inv₀ fun z => (hg.pos z).ne')
    (fun z => (inv_pos.mpr (hg.pos z)).le) (fun z w h => congrArg Inv.inv (hr z w h))
  change average W' (fun z => (G z)⁻¹) ≤ (1 + d) * average V' (fun z => (G z)⁻¹) at hi
  rw [inverse_tilt hw he hg, inverse_tilt hv he' hg] at hi
  have hlo := lower (avg_pos hw hg) (avg_pos hv hg) hd hi
  unfold deficit
  rw [average_sub hv' (ratio_positive hw hv S).cont, tilted hv he', ← hshift]
  linarith

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
