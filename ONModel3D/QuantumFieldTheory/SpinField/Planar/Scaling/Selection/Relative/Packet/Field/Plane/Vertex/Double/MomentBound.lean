module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Optimize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Passage
import Mathlib.Tactic.Ring

/-! Interpolate the bounded Kelvin estimate in the original
two-sided record and return to the physical height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress MeasureTheory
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

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x : Point 2} {q : Spacing}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "R" => Collision.Mirror.point 0

def invertedHeight (x : Point 2) (hx : 0 < x 0) : Spacing :=
  ⟨(inversion x) 0,inversion_upper hx⟩

theorem inversion_forecast_moment (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (m : Markov ρ (info (upper normal 0)) (info (lower normal 0)) zeroRecord)
    (hx : 0 < x 0) (hq : q.val ≤ x 0)
    {D E : Set (Point 2)} {c : ℕ → Cut}
    (hθ : MeasurePreserving zeroMirror ρ ρ) (hc : Recovery.Block.Generates D (normalizedLaw Q) c)
    (hD : D ⊆ offPole) (hD' : R '' D ⊆ offPole) (hE : E ⊆ offPole) (hE' : R '' E ⊆ offPole)
    (hF : inversion '' D ⊆ E) (hF' : inversion '' (R '' D) ⊆ R '' E)
    {A γ : ℝ}
    (hbounded : ∀ W : Radial.Ambient Q, AEStronglyMeasurable[info E ⊔ info (R '' E)] W ρ →
      (∀ᵐ ω ∂ρ, |W ω| ≤ 1) →
      |⟪insertion s h z (inversion x) (halfHeight (invertedHeight x hx)),zeroForecast Q W⟫| ≤
        A*(invertedHeight x hx).val^(-1+γ))
    (W : Radial.Ambient Q) (hW : AEStronglyMeasurable[info D ⊔ info (R '' D)] W ρ)
    {p : ℕ} (hp : 2 ≤ p) (hWp : MemLp W p ρ) :
    let η := γ-2*(2+γ)/(p:ℝ)
    |⟪insertion s h z x q,zeroForecast Q W⟫| ≤
      (A+8*‖z‖)*lpNorm W p ρ * ((x 0)^(-1+η)*(radius x^2)^(-2-η)) := by
  let t := invertedHeight x hx
  let Z := insertion s h z (inversion x) (halfHeight t)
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
  have hZ : ‖Z‖ = 8 * ‖z‖ * t.val^(-(3:ℝ)) := by
    rw [show Z = insertion s h z (inversion x) (halfHeight t) from rfl,insertion_norm,
      Real.rpow_neg ht.le,show (3:ℝ) = (↑(3:ℕ):ℝ) from rfl,Real.rpow_natCast]
    change ((t.val/2)^3)⁻¹*‖z‖ = _
    rw [div_pow,inv_div,div_eq_mul_inv]
    ring
  have hquad (X : Radial.Ambient Q) (_hX : AEStronglyMeasurable[info D ⊔ info (R '' D)] X ρ) :
      |Λ X| ≤ (8*‖z‖)*t.val^(-(3:ℝ))*‖X‖ := by
    change |⟪Z,zeroForecast Q (invertObservation s (O X)).val⟫| ≤ _
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [← hZ]
    refine mul_le_mul_of_nonneg_left ((Projection.bound zeroRecord_le _).trans ?_) (norm_nonneg _)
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
  have hw := inversion_pair_forecast s h ho m hz hl hx₀ hq hr ⟨W,hmem W hW⟩
  let η := γ-2*(2+γ)/(p:ℝ)
  have hη : -1+γ-2*(2+γ)/(p:ℝ) = -1+η := by unfold η; ring
  rw [hη] at hI
  have hd := Geometry.radius_pos hx₀
  change |⟪insertion s h z x q,zeroForecast Q W⟫| ≤ _
  rw [show ⟪insertion s h z x q,zeroForecast Q W⟫ = _ from hw,abs_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hd 6))]
  refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr (pow_nonneg hd.le _))).trans_eq ?_
  change (radius x^6)⁻¹*((A+8*‖z‖) * t.val^(-1+η) * lpNorm W p ρ) = _
  calc
    _ = (A+8*‖z‖)*lpNorm W p ρ * ((radius x^6)⁻¹ * ((inversion x) 0)^(-1+η)) := by
      change _ = (A+8*‖z‖)*lpNorm W p ρ * ((radius x^6)⁻¹ * t.val^(-1+η))
      ring
    _ = _ := by rw [inversion_normal,inversion_height_factor hd hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
