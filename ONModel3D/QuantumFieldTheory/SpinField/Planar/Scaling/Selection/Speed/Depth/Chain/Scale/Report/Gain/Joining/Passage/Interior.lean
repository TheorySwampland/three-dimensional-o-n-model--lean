module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Recover the conditional logarithm from fixed-ratio annuli. The
center can be any prescribed box, and no lattice realization of the
limiting law is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Reference Carrier Meet.Reading
open Meet.Taylor (loss)
open Real (exp)
open scoped Classical Topology

namespace Passage

variable {A : Type} [Fintype A] [MeasurableSpace A] {p : Letters A} {κ C c : ℝ}

/-- Total variation of the splice with one more exterior. -/
def Annular (p : Letters A) (c C : ℝ) : Prop :=
  ∀ {m n N : ℕ}, 3*m ≤ 2*n → 4 ≤ n → ∀ hn : n ≤ N,
    discrepancy p (Critical.Cut.box_subset hn) (box m) ≤ C * exp (-(c*n))

variable [MeasurableSingletonClass A]

theorem Annular.limit (h : Annular p c C) (hc : 0 < c) (hκ : 0 < κ) (hp : Lower p κ) (m : ℕ) :
    ∃ F : Hilbert p, Tendsto (inside_stage p m) atTop (𝓝 F) := by
  let D (n : ℕ) := loss κ (box m) ^ 2 * (C * exp (-(c*n)))
  have hd {n N : ℕ} (hn : 3*m ≤ 2*n) (h₄ : 4 ≤ n) (he : n ≤ N) :
      ‖inside_stage p m N - inside_stage p m n‖ ^ 2 ≤ D n :=
    (inside_stage_difference hκ hp (by omega : m ≤ n) he).trans
      (mul_le_mul_of_nonneg_left (h hn h₄ he) (sq_nonneg _))
  have ht : Tendsto (fun n : ℕ => c*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C).const_mul
      (loss κ (box m) ^ 2)
  let s := 2*m+4
  have hshift : Tendsto (fun n : ℕ => n + s) atTop atTop := tendsto_add_atTop_nat s
  have hseq : CauchySeq (fun n => inside_stage p m (n+s)) := by
    refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt (D (n+s))) ?_ ?_
    · intro n N hn
      rw [dist_eq_norm, norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hd (by unfold s; omega) (by unfold s; omega)
        (Nat.add_le_add_right hn s))
    · simpa only [Real.sqrt_zero, Function.comp_apply] using (hD.comp hshift).sqrt
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete hseq
  exact ⟨F,(tendsto_add_atTop_iff_nat s).mp hF⟩

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
