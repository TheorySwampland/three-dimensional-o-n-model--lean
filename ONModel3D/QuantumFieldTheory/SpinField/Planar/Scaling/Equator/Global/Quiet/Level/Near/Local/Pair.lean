module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Local.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cancellation in the two localized probes. The interpolation
is performed on the actual compact perturbations. The two linear
terms add up to the smaller response of their sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local

open Critical Critical.Interaction NonGaussian Filter MeasureTheory Real Set
open Collision (State)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere (whole)
open Ward (atField Positive)
open Flux (unit_pos)
open Polar (doubled_smul)
open Interpolate (penalty)

variable {ν : State} {S : LatticeFamily} {p f g : RealTest} {P Q : FieldLaw 2}
    {x : Point 2} {c Δ s A B T r L t ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "X₀" => uniform u₀ hz
local notation "Y₀" => (T • X₀ : Lp ℝ 2 Q.toMeasure)

def loss (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (T ε A B r L : ℝ) :=
  let σ := Flux.unit * (observation hu T ε * Response.scaleFactor)
  let p := Band.pressure hu (2*T)
  2 * penalty (r*A/T*p) σ r L + Interpolate.scale *
    (r*B/T*p*6 + Interpolate.error σ r L) / r

theorem changed_positive {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (hf : Small Δ x s A f) (ht : 0 ≤ t) (hfit : t*A ≤ T) :
    Positive hu (T • uniform hu hz + t • reading hu f) := by
  obtain ⟨hl,-⟩ := sandwich hu hz hΔ hA hf ht T
  have h := ((positive hu hz hΔ).smul (sub_nonneg.mpr hfit)).add hl
  rwa [add_sub_cancel] at h

include hc in
theorem single (hT : 0 < T) (hε : 0 < ε) (hA : 0 ≤ A)
    (hf : Small Δ x s A f) (ht : 0 ≤ t) (hfit : t*A ≤ T) :
    let Z := reading u₀ (Mean.sample hε x)
    |atField (Y₀+t • reading u₀ f) Z - atField Y₀ Z| ≤ t*A/T * Band.pressure u₀ (2*T) := by
  intro Z
  have hh := Sphere.calibrate hν hS hp hQ hd
  obtain ⟨hl,hu⟩ := sandwich u₀ hz hh.1 hA hf ht T
  have hp' := positive u₀ hz hh.1
  have hq := Positive.window u₀ (Mean.sample_window hε x)
  refine (bracket hν hS hp hQ hd hT (mul_nonneg ht hA) hfit hp' hq hl hu).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold uniform
  rw [← doubled_smul,Mean.scalar u₀ hh.2.2 hh.1 hz hc _ (Mean.sample_window hε x)]
  exact sample_le u₀ hh.1.1.le _ hε x

include hc in
theorem pair (hT : 0 < T) (hs : 0 < s) (hε : 0 < ε) (hr : 1 ≤ r) (hL : r ≤ L)
    (hA : Ready u₀ T A s L) (hB : Ready u₀ T B s L)
    (hf : Small Δ x s A f) (hg : Small Δ x s A g) (he : Small Δ x s B (f+g)) :
    let Z := reading u₀ (Mean.sample hε x)
    |atField (Y₀ + reading u₀ f) Z + atField (Y₀ + reading u₀ g) Z - 2*atField Y₀ Z| ≤
      loss u₀ T ε A B r L := by
  intro Z
  have hh := Sphere.calibrate hν hS hp hQ hd
  let P := Flux.sphericalLaw u₀ hh.2.2 hh.1 hz T
  let σ := observation u₀ T ε * Response.scaleFactor
  have hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w) := rfl
  have hP' : P.toMeasure = Q.toMeasure.tilted Y₀ := by
    unfold uniform
    rw [← doubled_smul]
    exact Flux.law_identity hz hP
  have h₀ := (positive u₀ hz hh.1).smul hT.le
  have hσ := mul_pos (observation_pos u₀ T hε) Response.scale_pos
  have ht := probe hν hS hp hQ hd hc hz hP hT.le hε x
  have hfit {D t : ℝ} (hD : Ready u₀ T D s L) (ht : t ≤ r) : t*D ≤ T :=
    (mul_le_mul_of_nonneg_right (show t ≤ 4*L by linarith only [ht,hr,hL]) hD.nonneg).trans hD.fit
  have hid {D : ℝ} {a : RealTest} (hD : Ready u₀ T D s L) (ha : Small Δ x s D a)
      (t : ℝ) (ht : t ∈ Icc 0 r) :
      Interpolate.response P.toMeasure (Flux.shift P (reading u₀ a)) (Flux.shift P Z) t =
        atField (Y₀ + t • reading u₀ a) Z - atField Y₀ Z :=
    Flux.response hh.2.2 hP' h₀
      (changed_positive hz hh.1 hD.nonneg ha ht.1 (hfit hD ht.2)) Z
  have hstep {D : ℝ} {a : RealTest} (hD : Ready u₀ T D s L) (ha : Small Δ x s D a) :
      Interpolate.mixed P.toMeasure (Flux.shift P (reading u₀ a)) (Flux.shift P Z) L (Flux.unit*σ) ∧
      ∀ t ∈ Icc 0 r, |Interpolate.response P.toMeasure (Flux.shift P (reading u₀ a)) (Flux.shift P Z) t| ≤
        r*D/T * Band.pressure u₀ (2*T) := by
    refine ⟨Flux.mixed hσ ht (moment hν hS hp hQ hd hc hz hP hT.le hs (hr.trans hL) hD ha),
      fun t ht => ?_⟩
    rw [hid hD ha t ht]
    exact (single hν hS hp hQ hd hc hz hT hε hD.nonneg ha ht.1 (hfit hD ht.2)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht.2 hD.nonneg) hT.le) (abs_nonneg _))
  obtain ⟨h₁,h₂⟩ := hstep hA hf
  obtain ⟨h₃,h₄⟩ := hstep hA hg
  obtain ⟨h₅,h₆⟩ := hstep hB he
  have hi (W : Lp ℝ 2 Q.toMeasure) : Integrable (⇑W) P.toMeasure := by
    rw [hP']
    exact h₀.integrable hh.2.2 _
  have hac : P.toMeasure ≪ Q.toMeasure := hP' ▸ tilted_absolutelyContinuous _ _
  have hsum : Flux.shift P (reading u₀ (f+g)) =ᵐ[P.toMeasure]
      Flux.shift P (reading u₀ f) + Flux.shift P (reading u₀ g) := by
    rw [show reading u₀ (f+g) = reading u₀ f + reading u₀ g from map_add (Stack.readLinear u₀) _ _]
    exact Flux.shift_add (hi _) (hi _) (hac.ae_le (Lp.coeFn_add _ _))
  have hm {D : ℝ} (hD : 0 ≤ D) : 0 ≤ r*D/T * Band.pressure u₀ (2*T) :=
    mul_nonneg (div_nonneg (mul_nonneg (zero_le_one.trans hr) hD) hT.le) (abs_nonneg _)
  have hn := Interpolate.pair h₁ h₃ h₅ hsum (mul_pos unit_pos hσ) hr hL
    (hm hA.nonneg) (hm hB.nonneg) (Flux.centered (hi _)) h₂ h₄ h₆
  rw [hid hA hf 1 ⟨zero_le_one,hr⟩,hid hA hg 1 ⟨zero_le_one,hr⟩,one_smul,one_smul] at hn
  refine le_trans (le_of_eq (congrArg abs ?_)) hn
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local
end
