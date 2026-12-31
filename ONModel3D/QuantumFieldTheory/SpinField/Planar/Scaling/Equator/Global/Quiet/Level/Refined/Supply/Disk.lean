module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimates on every sufficiently small disk in a fixed bounded
set of centers, for all sources with a hole about its pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Supply

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius Scales)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field.Annulus (moveEquiv)
open Disk (shiftKeeps)
open Inversion (denominator denominator_pos)
open scoped Topology ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ d A B : ℝ} {w : ℂ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y : Lp ℝ 2 Q.toMeasure}

open Metric NonGaussian
open UniqueCFT.Modular (Cyclic standard)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Level.Even.Sign (antipode)
open Level.Even (Positive)
open Relocate (moved Across)
open Quarter (Control)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {R C ε : ℝ}
    {hd : Scales Q Δ} {hc : Stress.ConformalLaw Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

def Available (hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ)
    (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (A B : ℝ) : Prop :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ {w : ℂ} {R : ℝ} {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure},
    ‖w‖ ≤ B → 0 < R → R ≤ 1 → Upper (3-Δ) A F → Focus.Outside R (moved w F) →
    DensityReads hu (future.indicator F) X →
    ∀ hx : MemLp (fun z => exp (X z)) 2 Q.toMeasure, ∃ y : H,
      ‖j (fieldSource hx)‖ = 1 ∧ ‖y‖ = 1 ∧ Decay.Flip (planeNet G.net) G.vacuum (j (fieldSource hx)) y ∧
      Control (planeNet G.net (ball w R)) G.vacuum (j (fieldSource hx)) y C (D*R^(2*Δ))

theorem opposite (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : Upper (3-Δ) A F) (hA : 0 < A) (hX : DensityReads hu (future.indicator F) X) :
    MemLp (fun z => exp (-X z)) 2 Q.toMeasure := by
  have hw : Tame Q.toMeasure rate (A*prepareScale Δ) (fun z => -X z) :=
    (Polar.tame_neg (hX.control hΔ hg h hA)).congr (Lp.coeFn_neg X)
  exact hw.exp_mem rate_pos (mul_pos hA (prepareScale_pos Δ))

theorem available (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hj : j (Recovery.Plane.vacuum Q) = G.vacuum)
    {m : MomentFamily 2} {hr : RepresentsMoments Q m}
    {h₁ : Cyclic (G.net.cut 0) G.vacuum} {h₂ : Cyclic (G.net.cut 0).commutant G.vacuum}
    (he : AngleReach j (standard h₁ h₂) (tilt_preserving hν hS hp hQ))
    (hact : Fan.Acts (G.net.cut 0) j hr c)
    (hs : Slides hc G j) (ha : Disk.Covers hd hc hm G j)
    {k : Keeps Q antipode} (hk : Reverses G j k) (hA : 0 < A) (B : ℝ) :
    Available hu G j A B := by
  obtain ⟨b,hb,hl⟩ := id hQ
  have hΩ : ‖G.vacuum‖ = 1 := by rw [← hj,j.norm_map,Recovery.Plane.norm_vacuum]
  let E := 2*(A*prepareScale Δ)
  have hE : 0 < E := mul_pos two_pos (mul_pos hA (prepareScale_pos Δ))
  have ht := tilt_preserving hν hS hp hQ
  have hmirror := Recovery.Plane.mirror_preserving hν hS hl
  obtain ⟨C,hC,hc'⟩ := Quarter.external hν hS hp hQ hu hg hE hj hΩ he hmirror
  let A' := Relocate.coefficient B A (3-Δ)
  have hA' : 0 < A' := by unfold A' Relocate.coefficient; positivity
  let D := C*(2*Focus.mass A' Δ)^2
  refine ⟨2*Quarter.bound (E+1),D,by unfold Quarter.bound; positivity,by unfold D; positivity,?_⟩
  intro w R F X hw hR hR' h ho hX hx
  have h₀ : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have hδ : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hy := opposite hΔ hg h hA hX
  have hp' := zero_lt_one.trans_le (hX.one_le hν hS hb hl hn hΔ hg h hx)
  have hpX : Positive hu X := ⟨h.cut,fun n => (h.exhaust.window n).2,hX.limit hδ h.exhaust⟩
  refine ⟨j (fieldSource hy),(j.norm_map _).trans (fieldSource_norm hx hp'),
    (j.norm_map _).trans (fieldSource_norm hy (hp'.trans_eq (Quarter.norm_equal hpX k hx hy).symm)),
    flip hk hpX hx hy,?_⟩
  have h' := Relocate.upper hw h₀ h hA.le
  have hv := Focus.upper hR h₀ h' hA'.le
  have hB := mul_pos hA' (zero_lt_one.trans_le (Inversion.one_le_increase
    (Disk.pole R) (sqrt 2*R) (3-Δ)))
  obtain ⟨Y,hY⟩ := hv.reads hu hδ
  have hu' := hY.exp_mem hΔ hg hv hB
  have hv' := opposite hΔ hg hv hB hY
  have hy' := hY.one_le hν hS hb hl hn hΔ hg hv hu'
  have hpY : Positive hu Y := ⟨hv.cut,fun n => (hv.exhaust.window n).2,hY.limit hδ hv.exhaust⟩
  have hd' := Relocate.across hd hc hm hΔ hR hw h hA.le hX hY
  have hn' : ‖Quarter.turn ht hmirror Y‖ ≤ E := by
    refine (Prism.turn_norm ht hmirror Y).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← hd'.norm]
    exact le_of_sq_le_sq ((hX.norm_sq hδ).trans_lt (h.energy_lt hΔ hA)).le
      (mul_pos hA (prepareScale_pos Δ)).le
  have hf : Quarter.Outside (Focus.source R (3-Δ) (moved w F)) := by
    intro x hx hi
    by_contra hh
    linarith only [Focus.gap hR ho hx hh,hi,hR]
  obtain ⟨hμ,hε⟩ := Focus.reflected ht hmirror hΔ hR hR' h' hA'.le ho hY
  have hw' := Quarter.window hν hS hp hQ hn hΔ hg hact hv hB hf hY
  have hu'' := hc' hw' (mul_pos hB (prepareScale_pos Δ)) hpY hn' hμ hu' hv' hy'
  apply transfer hs ha hd' hx hy hu' hv'
  refine ⟨hu''.plus,hu''.minus,fun a ha hn => (hu''.both a ha hn).trans ?_⟩
  unfold D
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hε hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Supply
