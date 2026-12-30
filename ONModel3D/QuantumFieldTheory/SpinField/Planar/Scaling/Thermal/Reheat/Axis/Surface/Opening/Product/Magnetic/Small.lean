module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Small
import Mathlib.Tactic.Linarith

/-! Read the indicator of each small rectangle in its open margin.
A cover by local balls then gives the magnetic test condition on
the whole interior record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Loop.Time.Light.Recover
open Equator.Contact.Outer.Multiply.Magnetic
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Footprint (completed patchGerm)
open Recovery.Plane.Local (rectangle)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)
open Metric
open Equator.Loop.Time.Lower.Surface (fixed_test)
open Equator.Plane (block)
open Redraw (flag)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)
local notation "mag" => Product.Magnetic.j r hS hR hu hv ht he

local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {s : Set (Field 2)} {D E : Set ℂ}
    {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

omit [IsProbabilityMeasure ρ] in
include r he hv in
theorem cylinder (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen D)
    (hs : MeasurableSet[rectangleRecord μ D] s) :
    ∃ b : ℕ → Reading, (∀ i σ, 0 ≤ (b i).value σ) ∧
      Square ρ (fun i x => (b i).value (π i x)) (mark s ∘ g) ∧
      Wave.On V (Multiply.Rows.patch (sites t alignedPose D)) (Reading.multiplier b) := by
  classical
  let L (φ : Field 2) : Bool := if φ ∈ s then true else false
  have hL (j : Bool) : MeasurableSet[rectangleRecord μ D] (L ⁻¹' {j}) := by
    have ht : L ⁻¹' {true} = s := by ext φ; simp [L]
    have hf : L ⁻¹' {false} = sᶜ := by ext φ; simp [L]
    cases j
    · rw [hf]
      exact hs.compl
    rw [ht]
    exact hs
  have hflag : (fun φ => flag true (L φ)) = mark s := by
    funext φ
    by_cases h : φ ∈ s <;> simp [mark,L,flag,h]
  obtain ⟨F,hF,hSq⟩ := rectangleRecord_label r hi ho hL
  have hF' (i : ℕ) (j : Bool) :
      MeasurableSet[Entry.Reveal.seen ↑(sites t alignedPose D i)] (F i ⁻¹' {j}) := by
    rw [← sampledInformation_aligned he hD i]
    exact hF i j
  let P := sites t alignedPose D
  choose m hm using fun i => Entry.approx (ν := (XY.freeState (β i)).toMeasure) (A := P i) (hF' i)
  obtain ⟨k,hk⟩ := Surface.Plane.Arm.Exhaust.diagonal_square
    (ν := fun n => (XY.freeState (β n)).toMeasure)
    (b := fun j i l σ => flag j (m i l (Entry.observe (block l (P i)) σ)))
    (a := fun j i σ => flag j (F i σ)) (f := fun j x => flag j (L (g x)))
    r.mesh (fun j i => hm i j) hSq
  let b (i : ℕ) : Reading :=
    ⟨block (k i) (P i),fun w => flag true (m i (k i) w),by
      intro w
      unfold flag
      split_ifs <;> norm_num⟩
  refine ⟨b,?_,?_,?_⟩
  · intro i σ
    change 0 ≤ flag true (m i (k i) (Entry.observe _ σ))
    unfold flag
    split_ifs <;> norm_num
  · rw [← hflag]
    exact hk k le_rfl true
  · exact Reading.multiplier_on b P hv fun i _ hi => (Equator.Plane.mem_block.mp hi).1

include r hS hR he in
set_option maxHeartbeats 850000 in
theorem rectangle_event (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen D)
    (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hm : ∀ X ∈ region V (Multiply.Rows.patch (sites t alignedPose D))
      (Multiply.Rows.patch_fit hv _), pullback realize X ∈ M ∧ pullback realize X ∈ A.commutant)
    {u v : ℂ} (hre : u.re ≤ v.re) (him : u.im ≤ v.im) (hsub : rectangle u v ⊆ D)
    (hs : MeasurableSet[patchGerm μ (rectangle u v)] s) :
    Event ρ π g realize A M s := by
  have h₀ := Recovery.Plane.Footprint.patch_le_zeroRecord μ _ _ hs
  obtain ⟨b,hb,hS',hX⟩ := cylinder r hv he hi hD ho (patch_le_rectangleRecord hre him hsub _ hs)
  let B := region V (Multiply.Rows.patch (sites t alignedPose D)) (Multiply.Rows.patch_fit hv _)
  have hx : op V b ∈ B := ⟨Reading.multiplier b,hX,rfl⟩
  have hc := hm _ hx
  have hc₂ := (hm _ (B.mul_mem hx hx)).2
  exact ⟨h₀.2,b,hb,hS',Reduces.of_vacuum hcyc (op_self V b) hc.2 hc₂
    (event_vector r hS hR hu hv ht he h₀.2 h₀ hS') hc.1,hc.2⟩

theorem commutant_on (hc : compacts E ≤ A.commutant) (hD : Sweep.Window D) (hDE : closure D ⊆ E)
    (X) (hX : X ∈ region V (Multiply.Rows.patch (sites t alignedPose D)) (Multiply.Rows.patch_fit hv _)) :
    pullback realize X ∈ A.commutant := by
  obtain ⟨Y,hy,rfl⟩ := mem_region.mp hX
  rw [Surface.Plane.realize_observe]
  exact hc (Surface.Plane.observe_mem_compact β hv (ht.mono_left hu)
    ⟨closure D,hD.bounded.isCompact_closure,hDE,Eventually.of_forall fun p _ hp =>
      subset_closure ((fixed_test (t := t) hD p.1 p.2.1 _).mp hp)⟩ hy)

theorem local_ball {z : ℂ} {δ d : ℝ} (hd : 0 < δ) (hd' : 3*δ ≤ d)
    (hm : locals (ball z d) ≤ M) (X)
    (hX : X ∈ region V (Multiply.Rows.patch (sites t alignedPose (ball z δ))) (Multiply.Rows.patch_fit hv _)) :
    pullback realize X ∈ M := by
  obtain ⟨Y,hy,rfl⟩ := mem_region.mp hX
  obtain ⟨u,v,h₁,h₂⟩ := enclosing_ball z hd
  have hw : Sweep.Window (ball z δ) := ⟨measurableSet_ball,isBounded_ball⟩
  rw [Surface.Plane.realize_observe]
  exact hm (Surface.Plane.observe_mem β hv (ht.mono_left hu)
    ⟨u,v,h₂.trans (Metric.ball_subset_ball hd'),Eventually.of_forall fun p _ hp =>
      h₁ ((fixed_test (t := t) hw p.1 p.2.1 _).mp hp)⟩ hy)

set_option maxHeartbeats 800000 in
theorem inside_mem (hi : Expands r) (ho : IsOpen E)
    (hcyc : Dense {y | ∃ R ∈ A, y = R vac}) (hc : compacts E ≤ A.commutant)
    (hm : Cover locals E M) {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ inside r E) :
    x ∈ magneticSpace mag A M vac := by
  obtain ⟨W,_,hw,heW,hx⟩ := hx
  obtain ⟨d,hd,hmd⟩ := hm _ hw heW
  obtain ⟨e,he',het⟩ := hw.exists_cthickening_subset_open ho heW
  let δ := min (d / 3) e
  have hδ : 0 < δ := lt_min (by positivity) he'
  have hd' : 3 * δ ≤ d := by linarith only [show δ ≤ d/3 from min_le_left _ _]
  refine pieces_mem r hS hR hu hv ht he ?_ (hx δ hδ)
  intro u v hre him hsub hdiam s hs
  have hu' : u ∈ Recovery.Plane.Local.rectangle u v := ⟨⟨le_rfl,hre⟩,⟨le_rfl,him⟩⟩
  have huW : u ∈ closure W := subset_closure (hsub hu')
  have hw' : Sweep.Window (ball u δ) := ⟨measurableSet_ball,isBounded_ball⟩
  have heB : closure (ball u δ) ⊆ E := by
    intro z hz
    have hl' := Metric.mem_closedBall.mp (closure_ball_subset_closedBall hz)
    exact het (mem_cthickening_of_dist_le z u e _ huW (hl'.trans (min_le_right _ _)))
  refine rectangle_event r hS hR hu hv ht he hi hw' isOpen_ball hcyc
    (fun X hX => ⟨local_ball (β := β) hu hv ht hδ hd' (hmd _ huW) X hX,commutant_on (β := β) hu hv ht hc hw' heB X hX⟩)
    hre him ?_ hs
  intro z hz
  exact Metric.mem_ball.mpr ((dist_le_diam_of_mem
    (Recovery.Plane.Contact.compact_rectangle u v).isBounded hz hu').trans_lt hdiam)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
