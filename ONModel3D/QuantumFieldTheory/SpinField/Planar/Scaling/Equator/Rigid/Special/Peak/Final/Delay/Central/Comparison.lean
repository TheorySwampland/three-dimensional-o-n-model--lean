module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The opening error is smaller than a linear curvature increment once the
wall exceeds the eighth power of the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

open Source.Expansion (Leg Posted measured Segment)
variable {h₀ : ℝ}

theorem Aperture.compare (h : Aperture F w G a q t b d x (σ^N)) (hk : Tariff G K)
    (hn : Degree G.V.σ N) (hs : σ ∈ Ioc (0:ℝ) 1) (hb : σ^8 ≤ b) (hl : Line F G f g) :
    Comparison σ (8*K^3*b^(-(4:ℝ))) (8*N) K
      (fun t => reading F w a x (affine f g (t/2)))
      (fun t => probe F a x (σ^N) (affine f g (t/2)) * ratio F G f g t ^ 2)
      (ratio F G f g) := by
  have hp := h.pos
  have hK := hk.pos
  have hi (s : ℝ) (ht : |s| ≤ 1/2) : Local G (affine f g (s/2)) :=
    hl.inner _ (by rw [abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]; linarith only [ht])
  obtain ⟨h₁,h₂⟩ := budget hk.unit ⟨hp,h.inside⟩
  refine ⟨hs,by positivity,hk.unit,fun s ht => ?_,hl.series,hl.lower hk,fun _ => hl.upper,
    fun s ht => ?_,?_⟩
  · exact (h.bound hk (hi s ht)).trans (mul_le_mul
      (by linarith only [h₂,show 0 ≤ K^3 by positivity])
      (rpow_le_rpow_of_exponent_ge hp h.inside (by norm_num))
      (by positivity) (by positivity))
  · rw [← sub_mul,abs_mul,abs_pow]
    refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
      (hl.upper ht))).trans ((h.error hk (hi s ht)).trans ?_)
    rw [mul_assoc (3*K^3),mul_assoc (8*K^3)]
    exact mul_le_mul h₂ (hn.error hs hb) (by have := hs.1; positivity) (by positivity)
  apply (h.series hk hl.active hl.positive).mono
  rw [← rpow_mul hs.1.le,show N * -(8:ℝ) = -(8*N) by ring]
  exact mul_le_mul_of_nonneg_right h₁ (rpow_nonneg hs.1.le _)

def lineCost (K A : ℝ) := 16*K^5*(A+17)

theorem Aperture.line (h : Aperture F w G a q t b d x (σ^N)) (hk : Tariff G K)
    (hn : Degree G.V.σ N) (hs : σ ∈ Ioc (0:ℝ) 1) (hb : σ^8 ≤ b) (hl : Line F G f g)
    (ha : Modulus (8*N) A) (hA : 1 ≤ A) (hv : v ∈ Icc (0:ℝ) (1/4)) :
    |reading F w a x (affine f g v) - reading F w a x f| ≤
      lineCost K A * (σ + σ^(-(1/64:ℝ))*v) * b^(-(4:ℝ)) := by
  have hi := (h.compare hk hn hs hb hl).price ha
    (show |2*v| ≤ 1/2 by rw [abs_of_nonneg (mul_nonneg two_pos.le hv.1)]; linarith only [hv.2])
  rw [mul_div_cancel_left₀ v two_ne_zero,zero_div,show affine f g 0 = f by simp [affine],
    abs_of_nonneg (mul_nonneg two_pos.le hv.1)] at hi
  have hp := h.pos
  have hK := hk.pos
  have hσ := hs.1
  have ha' := zero_lt_one.trans_le hA
  have hv' := hv.1
  unfold lineCost
  refine hi.trans ?_
  linarith only [show 0 ≤ K^5*A*σ*b^(-(4:ℝ)) by positivity,
    show 0 ≤ K^5*σ*b^(-(4:ℝ)) by positivity,
    show 0 ≤ K^5*σ^(-(1/64:ℝ))*v*b^(-(4:ℝ)) by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
