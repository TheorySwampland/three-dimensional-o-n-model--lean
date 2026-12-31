module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary

/-! Centering survives a moving posterior. This calculation uses
only preservation of the fine mean and translation invariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate translate_ae shift_preserves)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q p : Letters A} {m : ℕ} {K : Channel (width m) A}
    {X : Hilbert q} {k : ℕ} {d D : ℝ} {z : Update.Layers A}

def Centered (X : Hilbert q) := ⟪(Hilbert.tests q).one,X⟫ = 0

theorem Centered.add {Y : Hilbert q} (hx : Centered X) (hy : Centered Y) : Centered (X+Y) := by
  unfold Centered at *
  rw [inner_add_right,hx,hy,add_zero]

theorem Centered.layers (hq : ∀ S x, 0 < entries q S x) (hk : 2 ≤ k) (hd : 0 < d)
    (hz : Decays q k d D z) (hm : ∀ r, Spin.wordMean q r (z r) = 0) :
    Centered (summed q z) := by
  let Q := Hilbert.sample q hq
  have ht := Q.law.hasSum
    (Transport.summed_hasSum (k := 1) hd le_rfl (hz.mono hk le_rfl le_rfl))
  have he (r : ℕ) : Q.law ((Hilbert.tests q).expand (box r) (z r)) = 0 := by
    rw [← Q.total_average (box r)]
    simp_rw [Q.average_expand (show box r ⊆ box r from le_rfl)]
    exact (Balance.table_integral q hq (z r)).trans (hm r)
  exact ht.unique (hasSum_zero.congr_fun fun i => he i)

theorem law_integral (X : Hilbert q) :
    ⟪(Hilbert.tests q).one,X⟫ = ∫ x, X x ∂q.toMeasure := by
  simpa only [Measure.restrict_univ] using!
    L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top q.toMeasure _) X

theorem Centered.shift (hx : Centered X) (h : Homogeneous q) (i : Site) :
    Centered (translate h i X) := by
  rw [Centered,law_integral]
  refine (integral_congr_ae (translate_ae h i X)).trans ?_
  have hm := shift_preserves h i
  have hf : AEStronglyMeasurable (⇑X) (q.toMeasure.map (Reference.shift i)) := by
    rw [hm.map_eq]
    exact (Lp.memLp X).aestronglyMeasurable
  exact (integral_map hm.measurable.aemeasurable hf).symm.trans
    (by rw [hm.map_eq,← law_integral]; exact hx)

theorem Centered.advance [Nonempty A] (hx : Centered X)
    (hh : Homogeneous q) (hq : ∀ S x, 0 < entries q S x) (hs : K.push q = p) :
    Centered (advance hh hq hs X) := by
  unfold Centered
  rw [advance_apply]
  refine (Meet.Reading.Reverse.expectation (Hilbert.sample q hq) hs (blockSum hh m X)).trans ?_
  rw [blockSum_apply,map_sum]
  exact sum_eq_zero fun i _ => hx.shift hh i.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
end
