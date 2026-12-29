module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak

/-! Weak compactness inside the ordinary local space gives a
single representative for all separated exterior readings. The
accuracy is sent to zero before the exterior height cutoff is removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Exterior)
open Planar.Recovery (location)
open Infrared.Moving (sample scaledMesh scaledUnit word)
open Stress.Shear.Net (Space localSpace)
open Stress.Shear.Net.Window (raw)
open Infrared.Moving (unitLaw)
open FirstZero.Ball (integrate)
open Critical.Interaction
open scoped InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {D η c C Δ ε : ℝ} {X : ℕ → Table} {F : Entries}

theorem continuous (hr : Motion.Regular F) (i j : Fin 3) {n : ℕ} (l : Fin n → Fin 2) :
    ContinuousOn (fun y => F n l y i j 0) (Sphere.exterior n) := by
  intro y hy
  have hi : Function.Injective (Fin.cons (0 : Point 2) y) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨k,hk⟩ =>
      Stress.Insertion.Radial.exterior_ne hy.2 k hk,hy.1⟩
  have hh : ContinuousAt (fun u : Config 2 n => (u,(0 : Point 2))) y := by fun_prop
  exact ((hr l y 0 hi i j).comp (f := fun u : Config 2 n => (u,(0 : Point 2))) hh).continuousWithinAt

theorem ordinary (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hs : Scales Q Δ) (hr : FirstZero.RegularLaw (unitLaw Q))
    (hD : 0 < D) (hX : Samples b a z X F D) (hw : Words hS b a z X F)
    (i j : Fin 3) :
    Sphere.Local (unitLaw Q) (fun n l y => F n l y i j) := by
  let e (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hb using fun n => estimate hS h hg hη hc hC hs hr hD hX hw i j
    (show 0 < e n by dsimp [e]; positivity)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let V := localSpace (unitLaw Q) 0 1
  obtain ⟨p,hp⟩ := Selection.Return.exists_weak_limit U (fun n => (u n).val)
    (B := 2*D) (Eventually.of_forall hu)
  have hm : p ∈ V := hp.mem_closed V.convex (Submodule.isClosed_topologicalClosure _)
    (Eventually.of_forall fun n => (u n).property)
  refine ⟨continuous (Reads.regular hX.reads h.fine) i j,hr.products,⟨p,hm⟩,?_⟩
  intro A hA
  let P := raw hr.products A
  let z := integrate (fun y => (Real.sqrt 2)^A.n * F A.n A.l y i j 0) A.f
  obtain ⟨L,_,hL⟩ := word_fourth_bounded h hS A
  let J := D^2 + (2*D)^2 + L
  have ht : Tendsto (fun n => ⟪(u n).val,P⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪p,P⟫_ℝ) := by
    simpa only [innerSL_apply_apply,real_inner_comm P] using hp (innerSL ℝ P)
  have hq (M : ℝ) (hM : 0 < M) : |z - ⟪p,P⟫_ℝ| ≤ J/M := by
    have hu₀ := he.mono_left (Ultrafilter.of_le (atTop : Filter ℕ))
    have hlim := (hu₀.mul_const M).add_const (J/M)
    rw [zero_mul,zero_add] at hlim
    exact le_of_tendsto_of_tendsto (ht.const_sub z).abs hlim
      (Eventually.of_forall fun n => hb n A hA L hL M hM)
  have hz : Tendsto (fun M : ℝ => J / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hz' : |z - ⟪p,P⟫_ℝ| ≤ 0 := ge_of_tendsto hz
    ((eventually_gt_atTop 0).mono hq)
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz' (abs_nonneg _)))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
