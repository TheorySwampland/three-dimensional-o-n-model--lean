module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Word
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Complement

/-! Correlation and exterior comparison for even words in the two
scalar states, continuity/scalar-phase/README.md, §2.3–2.4. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {β : ℝ}

theorem tendsto_vol_readings (b : Colour) (hb : 0 ≤ β) (F : Test) :
    Tendsto (fun r => readings (vol b β r) F) atTop (𝓝 (readings (state b β) F)) :=
  ((continuous_readings_test F).tendsto _).comp (tendsto_vol b hb)

theorem word_correlation (b : Colour) (hb : 0 ≤ β) (D E : Finset LatticeBond) :
    readings (state b β) (word D) * readings (state b β) (word E) ≤
      readings (state b β) (word D * word E) := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_vol_readings b hb (word D)).mul (tendsto_vol_readings b hb (word E)))
    (tendsto_vol_readings b hb (word D * word E)) ?_
  filter_upwards [eventually_core D, eventually_core E] with r hd he
  rw [vol_word b β hd, vol_word b β he, vol_word_mul b β hd he]
  let k := strength b r β
  have hz := ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos (bonds r) (term r) k
  unfold expectation
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hz hz) hz, ← mul_assoc,
    mul_comm (numerator _ _ _ (_ + _)) (numerator _ _ _ 0)]
  exact mul_le_mul_of_nonneg_right (numerator_mul_le _ _ _
    (fun e _ => strength_nonneg b hb e) _ _) hz.le

theorem word_complement (hb : 0 < β) {r : ℕ} {D E : Finset LatticeBond}
    (hd : D ⊆ core r) (he : Disjoint (core r) E) :
    Real.tanh β ^ E.card *
      (readings (state false β) (word D * word E) -
       readings (state false β) (word D) * readings (state false β) (word E)) ≤
      readings (state false β) (word D) - readings (vol false β r) (word D) := by
  have ht := tendsto_vol_readings false hb.le
  refine le_of_tendsto_of_tendsto
    (((ht (word D * word E)).sub ((ht (word D)).mul (ht (word E)))).const_mul _)
    ((ht (word D)).sub_const _) ?_
  filter_upwards [eventually_ge_atTop r, eventually_core E] with R hr hE
  have hD := hd.trans (core_mono hr)
  rw [vol_word_mul false β hD hE, vol_word false β hD, vol_word false β hE,
    vol_word false β hd]
  simp only [free_expectation]
  rw [← core_restrict hr β hd]
  exact complement (term R) hb (core_mono hr) hE he (∑ e ∈ D, term R e)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
