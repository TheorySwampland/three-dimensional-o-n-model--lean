module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Scaled.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After normalization the scaled difference has a fixed
preparation coefficient, independent of the deletion radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Scaled

open Critical MeasureTheory Real Set Metric
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped ENNReal

variable {Δ A δ t : ℝ} {F : Point 2 → ℝ} {z : Point 2}

open Disk (turn factor pole circle_pos)
open Cylinder (omitBall)
open Planar.Recovery.Plane (past halfSpace recordSpace)
open Critical.Interaction (Scales)
open scoped ContDiff

variable {Q : FieldLaw 2} {c σ L e : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y U V : Lp ℝ 2 Q.toMeasure}

open Filter NonGaussian
open Planar.Recovery.Plane (space vacuum)
open UniqueCFT.Modular (Cyclic standard)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Read.Mix (direction)
open Shade (amount amount_pos limit limit_pos rest marked Bounds)
open Focus (source)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {G : Ground H} {j : space Q →ₗᵢ[ℂ] H}
    {h₁ : Cyclic M Ω} {h₂ : Cyclic M.commutant Ω}
    {m : MomentFamily 2} {hr : RepresentsMoments Q m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω)
    (ha : AngleReach j (standard h₁ h₂) (tilt_preserving hν hS hp hQ))
    (hact : Fan.Acts M j hr c)
    (hL : 0 < L) (h : Upper (3-Δ) A F) (hA : 1 ≤ A)
    (a : Bounds Δ A L (limit L Δ A) δ e z) (he : 0 < e)
    (hX : DensityReads hu (future.indicator (source L (3-Δ) F)) X)
    (hY : DensityReads hu (future.indicator (source L (3-Δ) (rest F z δ))) Y)

def fee (L Δ A : ℝ) := 64*(prepareCost Δ*(amount L Δ A)^4+Clip.expense (limit L Δ A)+1)

theorem fee_nonneg (hA : 0 < A) (L Δ : ℝ) : 0 ≤ fee L Δ A := by
  have := prepareCost_pos Δ
  have := Clip.expense_nonneg (limit_pos hA L Δ)
  unfold fee
  positivity

def Paid (M : VonNeumannAlgebra H) (Ω x y : H) (e C : ℝ) : Prop :=
  ‖x-y‖ ≤ e ∧ Prepares M Ω (((e⁻¹:ℝ):ℂ) • (x-y)) C

omit [CompleteSpace H] in
theorem direction_eq (j : space Q →ₗᵢ[ℂ] H) (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    direction (j (expVector hx)) = j (fieldSource hx) := by
  rw [direction,j.norm_map,fieldSource,map_smul,Complex.ofReal_inv]

include hn hd hc hm hΔ hg hj ha hact hL h hA a he hX hY

theorem state (he' : e ≤ 1/32) (he'' : Noise.cost (limit L Δ A)*e ≤ 1/2)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure) :
    Paid M Ω (j (fieldSource hx)) (j (fieldSource hy)) e (fee L Δ A) := by
  obtain ⟨_,hb,hl⟩ := id hQ
  have hΩ : ‖Ω‖ ≤ 1 := by rw [← hj,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  have hA' := zero_lt_one.trans_le hA
  have hb' : 1 ≤ amount L Δ A :=
    one_le_mul_of_one_le_of_one_le hA (Inversion.one_le_increase _ _ _)
  have hv : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have k := Focus.upper hL hv h hA'.le
  have k' : Upper (3-Δ) (amount L Δ A) (source L (3-Δ) (rest F z δ)) :=
    Focus.upper hL hv (Cylinder.upper h z δ) hA'.le
  have hpx := hX.one_le hν hS hb hl hn hΔ hg k hx
  have hpy := hY.one_le hν hS hb hl hn hΔ hg k' hy
  have hr := pair hν hS hp hQ hd hc hm hΔ hg hj ha hact hL h hA a he hX hY
    (by linarith only [he']) hx hy
  have hi := DensityReads.prepares_half hν hS hp hQ hn hΔ hg hΩ hj ha hact k hb' hX hx
  rw [← direction_eq j hx] at hi
  rw [← direction_eq j hx,← direction_eq j hy]
  exact hr.normalized (limit_pos hA' _ _) he he' he''
    (hpx.trans_eq (j.norm_map _).symm) (hpy.trans_eq (j.norm_map _).symm)
    (mul_nonneg (prepareCost_pos _).le (by positivity)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Scaled
