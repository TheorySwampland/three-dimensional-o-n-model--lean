module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local
import Mathlib.Tactic.Linarith

/-! The small coordinate-rectangle algebra contains the diagonal
magnetic sector of every bounded patch with an open margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open Metric UniqueCFT.Entropy Loop.Time
open Light.Plane (samplePoint rectangle InRect observe_mem observe_mem_compact)
open Lower.Surface (fixed_test)
open Recovery.Plane.Contact (inside)
open Recovery.Plane.Contact.Interior (Expands)

def Cover {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Set ℂ → VonNeumannAlgebra H) (E : Set ℂ) (M : VonNeumannAlgebra H) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ E → ∃ δ > 0, ∀ z ∈ K, N (ball z δ) ≤ M

theorem enclosing_ball (z : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∃ a b : ℂ, ball z δ ⊆ rectangle a b ∧ rectangle a b ⊆ ball z (3*δ) := by
  refine ⟨⟨z.re-δ,z.im-δ⟩,⟨z.re+δ,z.im+δ⟩,?_,?_⟩
  · intro x hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    have hr := abs_lt.mp ((Complex.abs_re_le_norm (x-z)).trans_lt hx)
    have hi := abs_lt.mp ((Complex.abs_im_le_norm (x-z)).trans_lt hx)
    rw [Complex.sub_re] at hr
    rw [Complex.sub_im] at hi
    change ((z.re-δ ≤ x.re ∧ z.im-δ ≤ x.im) ∧ (x.re ≤ z.re+δ ∧ x.im ≤ z.im+δ))
    constructor <;> constructor <;> linarith
  · intro x hx
    change ((z.re-δ ≤ x.re ∧ z.im-δ ≤ x.im) ∧ (x.re ≤ z.re+δ ∧ x.im ≤ z.im+δ)) at hx
    rw [Metric.mem_ball,dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re,Complex.sub_im]
    have hr : |x.re-z.re| ≤ δ := abs_le.mpr (by constructor <;> linarith)
    have hi : |x.im-z.im| ≤ δ := abs_le.mpr (by constructor <;> linarith)
    linarith only [hr,hi,hd]

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {D E : Set ℂ}

theorem commutant_on (hc : compacts E ≤ A.commutant) (hD : Sweep.Window D) (hDE : closure D ⊆ E)
    (X) (hX : X ∈ region V (Rows.patch (sites t alignedPose D)) (Rows.patch_fit hv _)) :
    pullback realize X ∈ A.commutant := by
  obtain ⟨Y,hy,rfl⟩ := mem_region.mp hX
  rw [Light.Plane.realize_observe]
  exact hc (observe_mem_compact hν hv (ht.mono_left hu)
    ⟨closure D,hD.bounded.isCompact_closure,hDE,Eventually.of_forall fun p _ hp =>
      subset_closure ((fixed_test (t := t) hD p.1 p.2.1 _).mp hp)⟩ hy)

theorem local_ball {z : ℂ} {δ d : ℝ} (hd : 0 < δ) (hd' : 3*δ ≤ d)
    (hm : locals (ball z d) ≤ M) (X)
    (hX : X ∈ region V (Rows.patch (sites t alignedPose (ball z δ))) (Rows.patch_fit hv _)) :
    pullback realize X ∈ M := by
  obtain ⟨Y,hy,rfl⟩ := mem_region.mp hX
  obtain ⟨u,v,h₁,h₂⟩ := enclosing_ball z hd
  have hw : Sweep.Window (ball z δ) := ⟨measurableSet_ball,isBounded_ball⟩
  rw [Light.Plane.realize_observe]
  exact hm (observe_mem hν hv (ht.mono_left hu)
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
  refine pieces_mem r hν hS ha hl hn hu hv ht he ?_ (hx δ hδ)
  intro u v hre him hsub hdiam s hs
  have hu' : u ∈ Recovery.Plane.Local.rectangle u v := ⟨⟨le_rfl,hre⟩,⟨le_rfl,him⟩⟩
  have huW : u ∈ closure W := subset_closure (hsub hu')
  have hw' : Sweep.Window (ball u δ) := ⟨measurableSet_ball,isBounded_ball⟩
  have heB : closure (ball u δ) ⊆ E := by
    intro z hz
    have hl' := Metric.mem_closedBall.mp (closure_ball_subset_closedBall hz)
    exact het (mem_cthickening_of_dist_le z u e _ huW (hl'.trans (min_le_right _ _)))
  refine rectangle_event r hν hS ha hl hn hu hv ht he hi hw' isOpen_ball hcyc
    (fun X hX => ⟨local_ball hν hu hv ht hδ hd' (hmd _ huW) X hX,commutant_on hν hu hv ht hc hw' heB X hX⟩)
    hre him ?_ hs
  intro z hz
  exact Metric.mem_ball.mpr ((dist_le_diam_of_mem
    (Recovery.Plane.Contact.compact_rectangle u v).isBounded hz hu').trans_lt hdiam)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
