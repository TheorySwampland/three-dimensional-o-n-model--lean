module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Choice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample

/-! Limits of thermal table entries, with the temperature fixed by the outer index. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Predict

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator
open Equator.Loop.Time
open Equator.Loop.Time.Light.Wave (rest restrictBits)
open Selection.Network.Eliminate.Origin.Outside (record_integral)
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Hole.Entropy (sum_weight_mul_restrict)
open scoped Topology

local notation "Bits" => UniqueCFT.Entropy.Pattern
local notation "massOf" => UniqueCFT.Entropy.weight

private theorem table_limit (β : ℕ → Length.Band)
    (i : ℕ) (b c : Reading) (F : ℝ → ℝ → ℝ) :
    Tendsto (fun nk : ℕ × ℕ => let p : Light.Index := (i,nk)
      ∑ w : Law.Words p, Law.mass β p w * F (b.wave p w) (c.wave p w))
      (atTop.curry atTop) (𝓝 (∫ σ, F (b.value σ) (c.value σ) ∂(XY.freeState (β i)).toMeasure)) := by
  let D := b.s ∪ c.s
  let f (w : Bits D) := F (b.f (restrictBits Finset.subset_union_left w))
    (c.f (restrictBits Finset.subset_union_right w))
  have hm : MeasurePreserving Equator.Plane.word (XY.freeState (β i)).toMeasure
      (Equator.Plane.data (XY.freeState (β i))).toMeasure :=
    ⟨Equator.Plane.measurable_word, by rw [Equator.Plane.data,ProbabilityMeasure.toMeasure_map]⟩
  have href : (∑ w : Bits D, massOf (Equator.Plane.data (XY.freeState (β i))) w * f w) =
      ∫ σ, F (b.value σ) (c.value σ) ∂(XY.freeState (β i)).toMeasure := by
    rw [record_integral (Equator.Plane.data (XY.freeState (β i))) hm D f]
    rfl
  have hsub (w : Bits D) : Tendsto (fun n => massOf (Equator.Plane.data (Surface.sample (β i) n)) w)
      atTop (𝓝 (massOf (Equator.Plane.data (XY.freeState (β i))) w)) := by
    exact Surface.Plane.weight_limit (β i) w
  have hfin : Tendsto (fun n => ∑ w : Bits D, massOf (Equator.Plane.data (Surface.sample (β i) n)) w * f w)
      atTop (𝓝 (∑ w : Bits D, massOf (Equator.Plane.data (XY.freeState (β i))) w * f w)) :=
    tendsto_finsetSum _ fun w _ => (hsub w).mul_const (f w)
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop.curry atTop) atTop :=
    tendsto_fst.mono_left curry_le_prod
  rw [← href]
  apply (hfin.comp hfst).congr'
  obtain ⟨m,hm⟩ := (tendsto_atTop.mp Light.Plane.shell_exhaust D).exists
  apply eventually_curry_iff.mpr
  filter_upwards [Equator.Plane.Limit.eventually_layer (Equator.Plane.layer m)] with n hn
  filter_upwards [eventually_ge_atTop m] with k hk
  let p : Light.Index := (i,n,k)
  have hD : D ⊆ Light.Patch.total p := hm.trans (Equator.Plane.block_mono hk hn)
  have hb : b.s ⊆ Light.Patch.total p := Finset.subset_union_left.trans hD
  have hc : c.s ⊆ Light.Patch.total p := Finset.subset_union_right.trans hD
  change (∑ w : Bits D, massOf (Equator.Plane.data (Surface.sample (β i) n)) w * f w) =
    ∑ w : Law.Words p, Law.mass β p w * F (b.wave p w) (c.wave p w)
  rw [← sum_weight_mul_restrict (Equator.Plane.data (Surface.sample (β i) n)) hD f]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Reading.wave,dite_eq_left hb,Reading.wave,dite_eq_left hc]
  rfl

theorem table_sq_limit (β : ℕ → Length.Band)
    (i : ℕ) (b c : Reading) :
    Tendsto (fun nk : ℕ × ℕ => let p : Light.Index := (i,nk)
      ∑ w : Law.Words p, Law.mass β p w * (b.wave p w - c.wave p w)^2)
      (atTop.curry atTop) (𝓝 (‖b.lattice (XY.freeState (β i)) - c.lattice (XY.freeState (β i))‖^2)) := by
  rw [b.norm_sub_lattice_sq (XY.freeState (β i)) c]
  exact table_limit β i b c fun x y => (x-y)^2

theorem table_mul_limit (β : ℕ → Length.Band)
    (i : ℕ) (b c : Reading) :
    Tendsto (fun nk : ℕ × ℕ => let p : Light.Index := (i,nk)
      ∑ w : Law.Words p, Law.mass β p w * (b.wave p w * c.wave p w))
      (atTop.curry atTop) (𝓝 (∫ σ, b.value σ * c.value σ ∂(XY.freeState (β i)).toMeasure)) :=
  table_limit β i b c (· * ·)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Predict
end
