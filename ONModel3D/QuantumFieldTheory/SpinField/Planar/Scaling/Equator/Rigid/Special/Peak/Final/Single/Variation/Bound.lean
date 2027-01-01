module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Variation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Change.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the one-sided modulus to each real direction separately. For a fixed distant sensor there is no aperture subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Source.Expansion (affine_blank)
variable {θ : ℝ}
open Source.Insertion (leg charge drift driveTest Tangent cov_comm cum point_bounded)
open Source.Expansion (tiltLeg limits)
variable {W G g₁ g₂ : Point 2 → ℝ}

private theorem derivative_bound {G : ℝ → ℝ} {p R : ℝ}
    (h : HasDerivAt G p 0) (he : ∀ r ∈ Ioc (0:ℝ) (1/4), |G r-G 0| ≤ R*r) :
    |p| ≤ R := by
  refine le_of_tendsto h.tendsto_slope_zero_right.abs ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/4)] with r hr
  simp only [zero_add,smul_eq_mul,← div_eq_inv_mul,abs_div,abs_of_pos hr.1]
  exact (div_le_iff₀ hr.1).mpr (he r hr)


namespace Control

variable (h : Control F s n m k a q t l u C J E K D M L H)
include h


theorem effect_bound (hf : Base s f) (hg : Increment g)
    (hc : Counts F s u a D ω) (hx : 1 ≤ ‖x‖) :
    |effect F u f g ω (F.point x)| ≤ 9*H^3*a := by
  have hh := h.station
  have hu : cut u x = 0 := cut_zero hh.pos (by linarith only [hh.thin,hx])
  have he := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hp := hh.slice.size
  have hH := h.unit
  refine derivative_bound (effect_hasDeriv hh.ready.smooth hh.scalar hf.source.toCompactSource
    hg.source.toCompactSource (point_bounded hh.ready.smooth _) u ω) ?_
  intro r hr
  have hd := h.change hf hg hc he ⟨hr.1.le,hr.2⟩
  simp only [legMean,hu,zero_mul,sub_zero] at hd
  simp only [show affine f g 0 = f by simp [affine]]
  exact hd.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (weight_small hh.pos hx) (by positivity :
      0 ≤ 3*H^3*a)).trans_eq (by ring)) hr.1.le)

theorem covariance (hf : PositiveSource f B) (hx : 1 ≤ ‖x‖) :
    |cov F f (F.point 0) (F.point x)| ≤ 4*H^2 := by
  have hH := h.unit
  have hh := h.point_pair hf (norm_pos_iff.mp (zero_lt_one.trans_le hx))
  rw [cov]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have he := mul_le_mul (h.point hf 0) (h.point hf x) (abs_nonneg _) (zero_le_one.trans hH)
  refine (add_le_add (hh.trans (mul_le_mul_of_nonneg_left (weight_small h.station.pos hx)
    (zero_le_one.trans hH))) he).trans ?_
  nlinarith only [hH]

theorem response_bound {w : Window} {σ T : ℝ} {c d y : Point 2}
    (hw : w.u = u) (hf : 0 < w.f) (hs : 0 < σ)
    (hy : 1 ≤ ‖y‖) (hU : 0 ≤ U) (hT : 0 ≤ T) (hg : Test T g)
    (hb : Base s (F.source (window w d) (length b σ c)))
    (hc : Counts F s u a D (length b σ c))
    (hd : |Source.Insertion.drift F.ν (F.t+length b σ c 0)| ≤ U*a)
    (ha : ∃ g₁ g₂, Increment g₁ ∧ Increment g₂ ∧
      driveTest F (F.source (window w d) (length b σ c)) (length b σ c) g =
        (U*T) • (g₁-g₂)) :
    |response F w b σ c d y g| ≤ (18*U*H^3+U*B*(4*H^2))*a*T := by
  obtain ⟨g₁,g₂,h₁,h₂,he⟩ := ha
  have hh := h.station
  have hp := hh.slice.size
  have hH := h.unit
  have hB := s.field
  rw [response_linear s.P.free hh.ready.smooth hh.scalar hf hs hg.1 hb.source.toCompactSource
    h₁.source.toCompactSource h₂.source.toCompactSource he,hw]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg hU hT),abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (hb.positive.range 0).1]
  have hj := (abs_sub ..).trans (add_le_add (h.effect_bound hb h₁ hc hy) (h.effect_bound hb h₂ hc hy))
  have hv := mul_le_mul (mul_le_mul (mul_le_mul hd (hb.positive.range 0).2
    (hb.positive.range 0).1 (by positivity)) (hg.2.1 0) (abs_nonneg _) (by positivity))
    (h.covariance hb.positive hy) (abs_nonneg _) (by positivity)
  exact (add_le_add (mul_le_mul_of_nonneg_left hj (mul_nonneg hU hT)) hv).trans_eq (by ring)

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
