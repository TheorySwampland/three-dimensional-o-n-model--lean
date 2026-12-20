module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mix

/-! Pair insertions in the scalar box laws. The limiting mixed
moment is needed for scalar-phase/README.md (17). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped InnerProductSpace

variable {r : ℕ} {β : ℝ}

theorem realizes_pair (x y : Site) :
    ∀ᶠ r in atTop, realizes r (pair x y) (atom r x + atom r y) := by
  filter_upwards [eventually_subset_box {x,y}] with r hr
  exact fill_pair (hr (by simp)) (hr (by simp)) _

theorem pair_table_nonneg (b : Colour) (hb : 0 < β) (x y : Site)
    (S : Finset LatticeBond) (a : ↥S → Digit) :
    0 ≤ readings (state b β) (pair x y * table β S a) :=
  table_nonneg b hb S a ((realizes_pair x y).mono fun _ h => ⟨_,h⟩)

theorem pair_nonneg (b : Colour) (hb : 0 ≤ β) (x y : Site) :
    0 ≤ readings (state b β) (pair x y) := by
  refine ge_of_tendsto (tendsto_vol_readings b hb _) ?_
  filter_upwards [realizes_pair x y] with r hr
  rw [vol_monomial b r β _ _ hr,expectation]
  exact div_nonneg (numerator_nonneg _ _ _ (fun e _ => strength_nonneg b hb e) _)
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _).le

theorem word_pair_le (b : Colour) (hb : 0 ≤ β) (D : Finset LatticeBond) (x y : Site) :
    readings (state b β) (word D) * readings (state b β) (pair x y) ≤
      readings (state b β) (word D * pair x y) := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_vol_readings b hb (word D)).mul (tendsto_vol_readings b hb (pair x y)))
    (tendsto_vol_readings b hb (word D * pair x y)) ?_
  filter_upwards [eventually_core D, realizes_pair x y] with r hd hp
  have hm : realizes r (word D * pair x y) ((∑ e ∈ D, term r e) + (atom r x + atom r y)) :=
    fun η => by rw [ContinuousMap.mul_apply,fill_word hd,hp η,← monomial_add]
  rw [vol_word b β hd,vol_monomial b r β _ _ hp,vol_monomial b r β _ _ hm]
  have hz := ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos
    (bonds r) (term r) (strength b r β)
  unfold expectation
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hz hz) hz, ← mul_assoc,
    mul_comm (numerator _ _ _ (_ + _)) (numerator _ _ _ 0)]
  exact mul_le_mul_of_nonneg_right (numerator_mul_le _ _ _
    (fun e _ => strength_nonneg b hb e) _ _) hz.le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
