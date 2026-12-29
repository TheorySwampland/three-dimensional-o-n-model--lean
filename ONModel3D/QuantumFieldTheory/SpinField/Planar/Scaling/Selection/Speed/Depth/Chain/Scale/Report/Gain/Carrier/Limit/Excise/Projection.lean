module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Total
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Finite cylinder projections converge in the Hilbert space of
any full letter law with positive finite marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Reference Meet.Reading LocalTest MeasureTheory Filter Finset Submodule
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A}

theorem window_localize (hp : ∀ S x, 0 < entries q S x) (S : Finset Site) (f : Hilbert q) :
    (window q S).starProjection f = (Hilbert.sample q hp).localize S f := by
  let Q := Hilbert.sample q hp
  rw [Sample.localize_apply]
  refine eq_starProjection_of_mem_orthogonal ?_ ((orthogonal_window q S _).mpr ?_)
  · rw [Sample.projection, Tests.expand]
    exact sum_mem fun x _ => (window q S).smul_mem _ (window_word S x)
  intro x
  have h := Q.average_residual S f x
  change (entries q S x)⁻¹ * ⟪(Hilbert.tests q).word S x, f - Q.projection S f⟫ = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (hp S x).ne')

private theorem full_window (q : Letters A) :
    (⨆ n : ℕ, window q (box n)).topologicalClosure = ⊤ := by
  let B := (⨆ n : ℕ, window q (box n)).topologicalClosure
  change B = ⊤
  rw [← orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  change f = 0
  refine Meet.Fisher.total_vector fun S x => ?_
  obtain ⟨n, hn⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  have hw : (Hilbert.tests q).word S x ∈ B :=
    le_topologicalClosure _ (le_iSup (fun j => window q (box j)) n
      (window_mono hn (window_word S x)))
  exact (B.mem_orthogonal f).mp hf _ hw

theorem full_localize (hp : ∀ S x, 0 < entries q S x) (f : Hilbert q) :
    Tendsto (fun n => (Hilbert.sample q hp).localize (box n) f) atTop (𝓝 f) := by
  have h := starProjection_tendsto_closure_iSup (fun n => window q (box n))
    (fun _ _ hn => window_mono (Critical.Cut.box_subset hn)) f
  simp only [window_localize hp, full_window, starProjection_top, ContinuousLinearMap.id_apply] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
