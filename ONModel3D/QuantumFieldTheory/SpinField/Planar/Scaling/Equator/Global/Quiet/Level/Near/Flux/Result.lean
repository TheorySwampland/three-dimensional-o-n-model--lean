module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two rim prices are measured around the same uniform
flux. The numerical assumptions involve only the two amplitudes,
the strip width, the test interval and the small entropy scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux

open Critical Critical.Interaction Filter MeasureTheory Real Set NonGaussian
open Planar.Recovery.Plane (future space mirror_preserving)
open Level.Near.Ward (Positive atField)
open Level.Near.Rim (Located halo)
open Polar (doubled)
open Sphere (whole half free)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open QFTInfra.Foundation (Point)
open scoped Topology

def budget (Δ A s p : ℝ) := 1 + π*(2*(2*width Δ A s p))

def expenses (Δ T s A D p q r L t : ℝ) :=
  2 * Tilt.error (budget Δ A s p) t +
    2 * π * loss r L A D (unit * (2*(π*width Δ 1 (2*s) q))) (T*width Δ 1 1 p)

structure Ready (Δ T s A D r L t : ℝ) : Prop where
  long : 1 ≤ r
  length : r ≤ L
  pos : 0 < t
  small : t ≤ 1
  odd : affordable Δ T A s L
  even : affordable Δ T D s L
  norm : 2^2 * (2*(size Δ A s*π)^2) < t^30/12

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {Δ T A s D r L t B τ : ℝ} {X Y x : Lp ℝ 2 Q.toMeasure} {Z : ℕ → Lp ℝ 2 Q.toMeasure}
    {F G : Point 2 → ℝ} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "c₀" => (√(Rigid.line Q 1))⁻¹
local notation "ht₀" => tilt_preserving hν hS hp hQ
local notation "base₀" => T • half (u₀)

include ha hl hn hc in
theorem individual
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω) (hΩ' : ‖Ω‖ ≤ 1)
    (hangle : AngleReach J (standard h h') ht₀)
    (hact : Fan.Acts M J hm c₀) (hM : Approximable M)
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : 0 < T) (hs : 0 < s)
    (hR : Ready Δ T s A D r L t)
    (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hZ : ∀ n, RayAction M J (Z n)) (hτ : 0 < τ)
    (hb : ∀ n, Tame Q.toMeasure rate τ (Z n)) (hlx : Tendsto Z atTop (𝓝 x))
    (htrace : Dyson.sweep ht₀ x = half u₀)
    (hF : Upper (3-Δ) B F) (hB : 1 ≤ B)
    (hx : DensityReads u₀ (future.indicator F) X)
    (he : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hw : Located u₀ A s (X-base₀)) :
    |Reference.price M Ω (J (fieldSource he)) -
      (2*π*(T * Band.flux Q X x) - free u₀ T)| ≤ Tilt.error (budget Δ A s (Band.pressure u₀ T)) t := by
  obtain ⟨f,g,U,V,hf,hg,hf',hg',_,_,hu,hv,hx'⟩ := hw
  have hA := hR.odd.1
  have hest := estimate (mirror_preserving hν hS hl) hν hS hp hQ hd hc hm hP hT.le hΔ hA.le hs
  have hσ := width_pos Δ hA.le hs (show 0 ≤ Band.pressure u₀ T from abs_nonneg _)
  have hfit : 2*A ≤ T := (mul_le_mul_of_nonneg_right
    (by linarith only [hR.long,hR.length] : 2 ≤ 8*L) hA.le).trans hR.odd.2.1
  exact Band.bound hν hS ha hl hn hp hQ hd hc hΩ hΩ' hangle hact hM hZ hτ hb hlx htrace
    hP hest hT hA hfit hσ (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
    hR.pos hR.small hR.norm hf hg hf' hg' hu hv hF hB hx he (by rw [← hx',add_sub_cancel])

private theorem combine {x y u v k d e f : ℝ}
    (hx : |x-(2*π*u-f)| ≤ d) (hy : |y-(2*π*v-f)| ≤ d)
    (h : |(u-k)+(v-k)| ≤ e) :
    |x+y-2*(2*π*k-f)| ≤ 2*d+2*π*e := by
  rw [abs_le] at hx hy h ⊢
  have hp : 0 ≤ 2*π := by positivity
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,mul_le_mul_of_nonneg_left h.1 hp,
    mul_le_mul_of_nonneg_left h.2 hp]

include ha hl hn hc in
theorem result
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω) (hΩ' : ‖Ω‖ ≤ 1)
    (hangle : AngleReach J (standard h h') ht₀)
    (hact : Fan.Acts M J hm c₀) (hM : Approximable M)
    (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4)) (hT : 0 < T) (hs : 0 < s)
    (hR : Ready Δ T s A D r L t)
    (hF : Upper (3-Δ) B F) (hG : Upper (3-Δ) B G) (hB : 1 ≤ B)
    (hx : DensityReads u₀ (future.indicator F) X) (hy : DensityReads u₀ (future.indicator G) Y)
    (he : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (he' : MemLp (fun w => exp (Y w)) 2 Q.toMeasure)
    (hw : Located u₀ A s (X-base₀)) (hw' : Located u₀ A s (Y-base₀))
    (hw'' : Located u₀ D s ((X-base₀)+(Y-base₀))) :
    |Reference.price M Ω (J (fieldSource he)) + Reference.price M Ω (J (fieldSource he')) -
      2*(T * deriv (free u₀) T - free u₀ T)| ≤
      expenses Δ T s A D (Band.pressure u₀ T) (Band.pressure u₀ (2*T)) r L t := by
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hz := mirror_preserving hν hS hl
  let P := Flux.sphericalLaw u₀ hh.2.2 hh.1 hz T
  have hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w) := rfl
  obtain ⟨x,Z,τ,hτ,hZ,hb,hlx,ht⟩ :=
    hemisphere_ray hν hS hp hQ hm u₀ hh.2.2 (prepare_dimension hν hS hp hQ hd)
  have hs' : Dyson.sweep ht₀ x = half u₀ := ht
  have hact' (n) : RayAction M J (Z n) :=
    hact (hZ n) ((Hemisphere.window (3-Δ) n).flatTest_inside _
      ⟨(half_pos pi_pos).le,half_le_self pi_pos.le⟩)
  have h₁ := individual hν hS ha hl hn hp hQ hd hc hΩ hΩ' hangle hact hM hΔ hT hs hR hP
    hact' hτ hb hlx hs' hF hB hx he hw
  have h₂ := individual hν hS ha hl hn hp hQ hd hc hΩ hΩ' hangle hact hM hΔ hT hs hR hP
    hact' hτ hb hlx hs' hG hB hy he' hw'
  have hest := estimate hz hν hS hp hQ hd hc hm hP hT.le hΔ zero_le_one zero_lt_one
  obtain ⟨ht',hpos⟩ := ray hest hT hZ hlx u₀
  have hσ := mul_pos hT (width_pos Δ zero_le_one zero_lt_one
    (show 0 ≤ Band.pressure u₀ T from abs_nonneg _))
  obtain ⟨U,hU⟩ := ((Rim.round s).upper (3-Δ)).reads u₀ hh.1
  have h₃ := halo_mean hz hν hS hp hQ hd hc hm hΔ hT hs hU
  have hw₀ := width_pos Δ zero_le_one (mul_pos zero_lt_two hs)
    (show 0 ≤ Band.pressure u₀ (2*T) from abs_nonneg _)
  have hC := mul_nonneg unit_pos.le (mul_nonneg zero_le_two (mul_nonneg pi_pos.le hw₀.le))
  have h₄ := pair hz hν hS hp hQ hd hc hm hP hΔ hT hs hR.long hR.length hR.odd hR.even
    hpos hs' hσ ht' hU h₃ hC (Positive.upper hh.1 hF hx) (Positive.upper hh.1 hG hy) hw hw' hw''
  rw [← baseline hz hh.2.2 hh.1 hs' T]
  exact combine h₁ h₂ h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Flux
end
