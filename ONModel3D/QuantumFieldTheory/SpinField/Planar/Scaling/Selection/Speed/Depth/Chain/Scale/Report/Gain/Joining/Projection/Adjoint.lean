module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak

/-! Choose the Hilbert adjoint on all finite words at once. Moving
the observation through the channel multiplies its shift by the
block width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Meet.Restart.Layer (translate)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n N : ℕ} {i : Site} {p : Letters A} {q : Letters B}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {H : Word A m → Law B} {V : Hilbert p} {Y : Hilbert q}

def Adjoint (H : Word A m → Law B) (V : Hilbert p) (Y : Hilbert q) : Prop :=
  ∀ n (g : Word B n → ℝ), ⟪(Hilbert.tests q).expand (box n) g,Y⟫ =
    ⟪coarseTest p H g,V⟫

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem lifted_crop (H : Word A m → Law B) (g : Word B n → ℝ)
    (h : StatisticalMechanics.move i (box n) ⊆ box N) :
    lifted H (g ∘ crop h) = lifted H g ∘ crop (block_place h m) := by
  funext x
  rw [Function.comp_apply,lifted,lifted,← crop_group h m x]
  exact (batch_crop h H (group A N m x)).mean g

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem coarse_shift (hh : Homogeneous p) (H : Word A m → Law B) (g : Word B n → ℝ)
    (h : StatisticalMechanics.move i (box n) ⊆ box N) :
    coarseTest p H (g ∘ crop h) = translate hh (width m • i) (coarseTest p H g) := by
  rw [coarseTest,lifted_crop H g h,expand_crop hh (block_place h m)]
  rfl

theorem Adjoint.translated (h : Adjoint H V Y) (hh : Homogeneous p) (hh' : Homogeneous q)
    (g : Word B n → ℝ) (i : Site) :
    ⟪(Hilbert.tests q).expand (box n) g,translate hh' i Y⟫ =
      ⟪coarseTest p H g,translate hh (width m • i) V⟫ := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box
    (StatisticalMechanics.move (-i) (box n))).exists
  have ht := h N (g ∘ crop hN)
  rw [expand_crop hh' hN,coarse_shift hh H g hN,smul_neg,translate_flip,translate_flip] at ht
  exact ht

theorem adjoint_exists (hr : Tile.Reports hp hq H) (hh : Homogeneous p)
    (hh' : Homogeneous q) (V : Hilbert p) :
    ∃ Y : Hilbert q, Adjoint H V Y ∧ ‖Y‖ ≤ ‖V‖ := by
  let F (n : ℕ) := (Hilbert.tests q).expand (box n) (column hp H V n)
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Y,hY⟩ := Selection.Return.exists_weak_limit u F (.of_forall (column_bound hr V))
  refine ⟨Y,?_,?_⟩
  · intro r g
    have ht := hY (innerSL ℝ ((Hilbert.tests q).expand (box r) g))
    simp only [innerSL_apply_apply] at ht
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [(eventually_ge_atTop r).filter_mono hu] with N hN
    have hw : StatisticalMechanics.move 0 (box r) ⊆ box N := by
      rw [Tier.move_zero]
      exact box_subset hN
    have he := column_pair hr V (g ∘ crop hw)
    rw [expand_crop hh' hw,coarse_shift hh H g hw,smul_zero,Meet.Restart.Layer.translate_zero,
      Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply] at he
    exact he.symm
  · have hy := hY.mem_closed (convex_closedBall (0 : Hilbert q) ‖V‖) Metric.isClosed_closedBall
      (.of_forall fun n => Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le (column_bound hr V n)))
    simpa only [Metric.mem_closedBall,dist_zero_right] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
