module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Plane.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.MomentBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interpolate the bounded estimate after inversion and return to the
physical height. For a height at least one the inverted aperture is
at most one and the cubic price applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Stress MeasureTheory
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Plane
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open Annulus.Symmetry (fixedEigen)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info info_mono info_le)
open Recovery (Cut)
open Plane.Projection (upper lower)
open scoped ENNReal RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x : Point 2} {q : Spacing}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "R" => Collision.Mirror.point 0

theorem inverted_small (hx : 1 ≤ x 0) :
    (invertedHeight x (zero_lt_one.trans_le hx)).val ≤ 1 := by
  have hx₀ : 0 < x 0 := zero_lt_one.trans_le hx
  have hd : x ≠ 0 := fun he => hx₀.ne' (by simp [he])
  have hr := Geometry.radius_pos hd
  have hn := (le_abs_self _).trans (normal_le_radius x)
  change (inversion x) 0 ≤ 1
  rw [inversion_normal,div_le_one (pow_pos hr 2)]
  nlinarith only [hn,hx]

private theorem height_factor {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (d η : ℝ) :
    (l^(2*d))⁻¹ * (t/l^2)^(-1+η) = t^(-1+η) * (l^2)^(1-d-η) := by
  have hs : 0 < l^2 := pow_pos hl 2
  have he : l^(2*d) = (l^2)^d := Real.rpow_natCast_mul hl.le 2 d
  rw [he,Real.div_rpow ht.le hs.le,← Real.rpow_neg hs.le,div_eq_mul_inv,← Real.rpow_neg hs.le,
    mul_left_comm,← Real.rpow_add hs]
  congr 2
  ring

theorem low_forecast_moment (hd : d ≤ 3) (hz : z ∈ fixedEigen s ho d) (hl : Lowest z)
    (m : Markov ρ (info (upper normal 0)) (info (lower normal 0)) zeroRecord)
    (hx₁ : 1 ≤ x 0) (hq : q.val ≤ x 0)
    {D E : Set (Point 2)} {c : ℕ → Cut}
    (hθ : MeasurePreserving zeroMirror ρ ρ) (hc : Recovery.Block.Generates D (normalizedLaw Q) c)
    (hD : D ⊆ offPole) (hD' : R '' D ⊆ offPole) (hE : E ⊆ offPole) (hE' : R '' E ⊆ offPole)
    (hF : inversion '' D ⊆ E) (hF' : inversion '' (R '' D) ⊆ R '' E)
    {A γ : ℝ}
    (hbounded : ∀ W : Radial.Ambient Q, AEStronglyMeasurable[info E ⊔ info (R '' E)] W ρ →
      (∀ᵐ ω ∂ρ, |W ω| ≤ 1) →
      |⟪emission s h d z (inversion x) (halfHeight (invertedHeight x (zero_lt_one.trans_le hx₁))),zeroForecast Q W⟫| ≤
        A*(invertedHeight x (zero_lt_one.trans_le hx₁)).val^(-1+γ))
    (W : Radial.Ambient Q) (hW : AEStronglyMeasurable[info D ⊔ info (R '' D)] W ρ)
    {p : ℕ} (hp : 2 ≤ p) (hWp : MemLp W p ρ) :
    let η := γ-2*(2+γ)/(p:ℝ)
    |⟪emission s h d z x q,zeroForecast Q W⟫| ≤
      (A+8*‖z‖)*lpNorm W p ρ * ((x 0)^(-1+η)*(radius x^2)^(1-d-η)) := by
  have hx : 0 < x 0 := zero_lt_one.trans_le hx₁
  let t := invertedHeight x hx
  let Z := emission s h d z (inversion x) (halfHeight t)
  let _ : CompleteSpace (Punctured s) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let O := (Punctured s).orthogonalProjectionOnto
  let K := (invertObservation s).toContinuousLinearEquiv.toContinuousLinearMap
  let P := (zeroForecast Q).comp ((Punctured s).subtypeL.comp (K.comp O))
  let Λ := (innerSL ℝ Z).comp P
  have hJ : info D ⊔ info (R '' D) ≤ instMeasurableSpaceField 2 := sup_le (info_le _) (info_le _)
  have hmem (X : Radial.Ambient Q) (hX : AEStronglyMeasurable[info D ⊔ info (R '' D)] X ρ) : X ∈ Punctured s :=
    Annulus.region_ae s.regular (hX.mono (sup_le (info_mono hD) (info_mono hD')))
  have he (X : Radial.Ambient Q) (hX : AEStronglyMeasurable[info D ⊔ info (R '' D)] X ρ) :
      Λ X = ⟪Z,zeroForecast Q (invertObservation s ⟨X,hmem X hX⟩).val⟫ := by
    change ⟪Z,zeroForecast Q (invertObservation s (O X)).val⟫ = _
    exact congrArg (fun Y : Punctured s => ⟪Z,zeroForecast Q (invertObservation s Y).val⟫)
      ((Punctured s).orthogonalProjectionOnto_mem_subspace_eq_self ⟨X,hmem X hX⟩)
  have hbd (X : Radial.Ambient Q) (hX : AEStronglyMeasurable[info D ⊔ info (R '' D)] X ρ)
      (hXb : ∀ᵐ ω ∂ρ, |X ω| ≤ 1) : |Λ X| ≤ A*t.val^(-1+γ) := by
    rw [he X hX]
    obtain ⟨hI,hIb⟩ := invert_bounded_read s hθ hc hD hD' hE hE' hF hF' ⟨X,hmem X hX⟩ hX hXb
    exact hbounded _ hI hIb
  have ht : 0 < t.val := t.property
  have hZ : ‖Z‖ ≤ 8 * ‖z‖ * t.val^(-(3:ℝ)) := by
    rw [show Z = emission s h d z (inversion x) (halfHeight t) from rfl,emission_norm]
    refine (mul_le_mul_of_nonneg_right (show ((halfHeight t).val^d)⁻¹ ≤ ((halfHeight t).val^3)⁻¹ from low_price hd (by
      change t.val/2 ≤ 1
      linarith only [inverted_small hx₁,show 0 < t.val from t.property,
        show t.val = (invertedHeight x (zero_lt_one.trans_le hx₁)).val from rfl]))
      (norm_nonneg z)).trans_eq ?_
    rw [Real.rpow_neg ht.le,show (3:ℝ) = (↑(3:ℕ):ℝ) from rfl,Real.rpow_natCast]
    change ((t.val/2)^3)⁻¹*‖z‖ = _
    rw [div_pow,inv_div,div_eq_mul_inv]
    ring
  have hquad (X : Radial.Ambient Q) (_hX : AEStronglyMeasurable[info D ⊔ info (R '' D)] X ρ) :
      |Λ X| ≤ (8*‖z‖)*t.val^(-(3:ℝ))*‖X‖ := by
    change |⟪Z,zeroForecast Q (invertObservation s (O X)).val⟫| ≤ _
    refine (abs_real_inner_le_norm ..).trans ?_
    refine mul_le_mul hZ ((Projection.bound zeroRecord_le _).trans ?_) (norm_nonneg _) (by positivity)
    change ‖invertObservation s (O X)‖ ≤ ‖X‖
    rw [(invertObservation s).norm_map]
    exact (Punctured s).norm_orthogonalProjectionOnto_apply_le X
  have hI := interpolation_height (mΩ := instMeasurableSpaceField 2) hJ Λ (A := A) (B := 8*‖z‖) (t := t.val) (γ := γ) (mul_nonneg (by norm_num) (norm_nonneg z))
    ht hbd hquad hW hp hWp
  rw [he W hW] at hI
  have hx₀ : x ≠ 0 := fun hx' => hx.ne' (by simp [hx'])
  have hr : (halfHeight t).val ≤ (inversion x) 0 := by
    change t.val/2 ≤ t.val
    linarith only [ht]
  have hw := emission_forecast s h ho m hd hz hl hx₀ hq hr ⟨W,hmem W hW⟩
  let η := γ-2*(2+γ)/(p:ℝ)
  have hη : -1+γ-2*(2+γ)/(p:ℝ) = -1+η := by unfold η; ring
  rw [hη] at hI
  have hr₀ := Geometry.radius_pos hx₀
  change |⟪emission s h d z x q,zeroForecast Q W⟫| ≤ _
  rw [show ⟪emission s h d z x q,zeroForecast Q W⟫ = _ from hw,abs_mul,
    abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hr₀ (2*d)))]
  refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr (Real.rpow_nonneg hr₀.le _))).trans_eq ?_
  change (radius x^(2*d))⁻¹*((A+8*‖z‖) * t.val^(-1+η) * lpNorm W p ρ) = _
  calc
    _ = (A+8*‖z‖)*lpNorm W p ρ * ((radius x^(2*d))⁻¹ * ((inversion x) 0)^(-1+η)) := by
      change _ = (A+8*‖z‖)*lpNorm W p ρ * ((radius x^(2*d))⁻¹ * t.val^(-1+η))
      ring
    _ = _ := by rw [inversion_normal,height_factor hr₀ hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
