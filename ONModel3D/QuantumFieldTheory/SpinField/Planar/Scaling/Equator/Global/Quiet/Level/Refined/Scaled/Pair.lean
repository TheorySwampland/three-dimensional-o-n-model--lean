module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Abstract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Shade.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clip.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two estimators use the very same angular mask before
clipping. Subtracting then costs the mixed difference error. -/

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

include hd hc hm hΔ hg hj ha hact hL h hA a he hX hY

theorem pair (he' : e ≤ 1)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure) :
    Clip.Pair M Ω (j (expVector hx)) (j (expVector hy)) (limit L Δ A) e := by
  have hΩ : ‖Ω‖ ≤ 1 := by rw [← hj,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  have hA' := zero_lt_one.trans_le hA
  have hs := limit_pos hA' L Δ
  have hi := amount_pos hA' L Δ
  have hv : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have k := Focus.upper hL hv h hA'.le
  have k' : Upper (3-Δ) (amount L Δ A) (source L (3-Δ) (rest F z δ)) :=
    Focus.upper hL hv (Cylinder.upper h z δ) hA'.le
  refine ⟨?_,?_⟩
  · rw [← map_sub,j.norm_map]
    exact Noise.single (hY.control hΔ hg k' hi)
      (Shade.close hd hc hm hΔ hg hL h hA' hX hY a he) hs (sq_pos_of_pos he)
      (pow_le_one₀ he.le he') hx hy
  intro t ht ht' r hr
  have hδ : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  obtain ⟨U,hU⟩ := (k.masked t).reads hu hδ
  obtain ⟨V,hV⟩ := (k'.masked t).reads hu hδ
  have hu' := hU.exp_mem hΔ hg (k.masked t) hi
  have hv' := hV.exp_mem hΔ hg (k'.masked t) hi
  have h₃ := Fan.masked hν hS hp hQ hΔ hg hact k hi ht ht' hU
  have h₄ := Fan.masked hν hS hp hQ hΔ hg hact k' hi ht ht' hV
  obtain ⟨P,hP,hp,hp'⟩ := h₃.prepare hΩ hj ha ht ht' hs hr (hU.control hΔ hg (k.masked t) hi) hu'
  obtain ⟨Q,hQ,hq,hq'⟩ := h₄.prepare hΩ hj ha ht ht' hs hr (hV.control hΔ hg (k'.masked t) hi) hv'
  refine ⟨P-Q,sub_mem hP hQ,(norm_sub_le ..).trans ?_,?_⟩
  · rw [two_mul]
    exact add_le_add hp hq
  rw [_root_.sub_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (j (expVector hu')-j (expVector hv')) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub,← map_sub,← map_sub,j.norm_map]
    exact (Shade.fits hd hc hm hΔ hg hL h hA' hX hY a he he' ht hU hV).project
      hs he he' ht ht' hx hy hu' hv'
  rw [sub_sub_sub_comm,two_mul,add_div]
  exact (norm_sub_le ..).trans (add_le_add hp' hq')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Scaled
