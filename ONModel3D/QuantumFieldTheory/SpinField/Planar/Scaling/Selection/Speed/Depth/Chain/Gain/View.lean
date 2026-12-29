module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Room

/-! Project inside the true cell but average in its enlarged
reference volume. A local absolute moment can be brought back
to the fourfold volume with a single pinning constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical MeasureTheory StatisticalMechanics LayerBridge.Surface
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Prediction (gap gap_cast gap_symm gap_triangle gap_le surround)
open Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Thermal.Exclusion.Wall.Prediction (Pin)
open NonGaussian (betaChi)
open Recovery.Layer.Match
open StatisticalMechanics renaming move → translated

open Equator.Window.Ramp.Budget.Plan.Scale
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Selection.Observation.Estimate
open scoped Classical

variable {H d α : ℝ} {l m n L : ℕ} {i : Site} {F A : Observable} {ν : State}

theorem outer (hH : 0 < H) (hp : Pin H) (hL : 1 ≤ L)
    (hf : Continuous F) (hs : DependsOn F (box L : Set Site)) :
    (∫ σ, |F σ| ∂(freeCube (reference L)).toMeasure) ≤
      H * ∫ σ, |F σ| ∂(freeCube L).toMeasure := by
  have hh := finite_one hH hp hL (IsBoundedObservable.of_continuous hf) hs
    (x := 0) (L := reference L) (by
      rw [Single.origin]
      exact Cut.box_subset (by unfold reference width; omega))
  have he (σ : SpinConfiguration 2) : StatisticalMechanics.shift 0 σ = σ := by
    funext x
    simp only [StatisticalMechanics.shift,zero_add]
  simpa only [he] using hh

def visible (l n : ℕ) (F : Observable) : Observable :=
  if n < 1499 then F else gibbsAverage (box (wallRadius l n-1)) F

theorem visible_continuous (l n : ℕ) (hf : Continuous F) : Continuous (visible l n F) := by
  unfold visible
  split
  · exact hf
  exact continuous_wall betaChi _ hf

theorem large_radius (hl : 1 ≤ l) (hn : 1499 ≤ n) :
    reference l ≤ wallRadius l n := by
  have he : 15 ≤ (n+1)/100 := by omega
  exact (show reference l ≤ 15*l by unfold reference width; omega).trans
    (Nat.mul_le_mul_right l he)

theorem Remainder.visible_support (h : Remainder ν α l F d)
    (hl : 1 ≤ l) (hn : 1499 ≤ n) :
    DependsOn (visible l n F) (box (wallRadius l n) : Set Site) := by
  have hr := wallRadius_large hl (show 199 ≤ n by omega)
  rw [visible,ite_eq_right (not_lt.mpr hn)]
  exact (wall_dependsOn (by omega : 0 < wallRadius l n) h.continuous.measurable
    (h.support.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega))))).mono
    (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem Remainder.visible_mean (h : Remainder ν α l F d)
    (hl : 1 ≤ l) (hn : 1499 ≤ n) :
    (∫ σ, |visible l n F σ| ∂(freeCube (wallRadius l n)).toMeasure) ≤
      d * Single.price ν α l (wallRadius l n) := by
  rw [visible,ite_eq_right (not_lt.mpr hn),← prediction_wall h.continuous.measurable]
  exact h.predict _ (large_radius hl hn)

theorem Remainder.project (h : Remainder ν α l F d)
    (hl : 1 ≤ l) (hr : gap 0 i + (n+1)/100 ≤ m) (ha : Continuous A)
    (hd : DependsOn A (translated (center 0 l i) (box (wallRadius l n)) : Set Site)ᶜ) :
    projected (combine m l) (cell l F i * A) ≤
      ∫ σ, |cell l (visible l n F) i σ| * |A σ|
        ∂(freeCube (reference (combine m l))).toMeasure := by
  have hL : 1 ≤ combine m l := by unfold combine; omega
  have hf := cell_continuous l h.continuous i
  by_cases hn : n < 1499
  · simpa only [visible,ite_eq_left hn,Pi.mul_apply,abs_mul] using
      projected_le hL (hf.mul ha)
  have hD : translated (center 0 l i) (box (wallRadius l n-1)) ⊆ box (combine m l-1) :=
    (Finset.map_subset_map.mpr (Cut.box_subset (Nat.sub_le _ 1))).trans (room hl hr)
  have hh := projected_product hL hD ha hf
    (hd.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr
      (Finset.map_subset_map.mpr (Cut.box_subset (Nat.sub_le _ 1))))))
  unfold cell at hh ⊢
  rw [visible,ite_eq_right hn,gibbsAverage_shift h.continuous.measurable]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
