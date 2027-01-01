module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At late depth the screening annulus fits within the source cutoff while
the intermediate aperture lies above both microscopic scales. -/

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

open Source.Motion (D Q D_pos Q_nonneg quadratic_norm)
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
variable {W y : ℝ} {p₀ : Point 2}
variable {β : ℝ}

structure Region (F : Frame) (w : Window) (G : Rig F.ν) (a q t M E N K R : ℝ) : Prop
    extends Ready F w G a q t where
  amplitude : a ≤ K
  tariff : Tariff G K
  degree : Degree G.V.σ N
  long : 0 ≤ M
  scale : E ≤ M
  rate : E*N ≤ M
  upper : 10^9*K ≤ exp M
  largeSource : exp (2*M) ≤ w.f
  insertion : w.u ≤ exp (-(2*M))
  tight : F.ρ ≤ exp (-(3*M))
  start : 1 ≤ R
  screen : ∀ R' ≥ R, ∀ A ≥ (1:ℝ), R'*A ≤ w.f →
    ∀ v ∈ Icc (0:ℝ) 1, ∀ τ ≥ (0:ℝ), τ*(R'*A)^2 ≤ 1 →
      ∃ β, Placement F A R' β K 4096 (profile F (6*R'*A) v τ)

namespace Region

variable (h : Region F w G a q t M E N K R)
include h

theorem pair (hx : exp (-(9/10*M)) ≤ ‖x‖) :
    Pair F w G a q t (inside G x) (wall x) x :=
  h.toReady.pair (h.insertion.trans (walls h.tariff hx h.long h.upper))

theorem growth (hs : exp (-E) ≤ σ) (hl : L ∈ Icc 1 (exp (M/4))) :
    4 * radius σ L ≤ w.f := by
  have he : reach σ ≤ exp (M/512) := by
    refine (rpow_le_rpow_of_nonpos (exp_pos _) hs
      (by norm_num : -(1/512:ℝ) ≤ 0)).trans ?_
    rw [← exp_mul,exp_le_exp]
    linarith only [h.scale]
  have ht : 192 ≤ exp M := by linarith only [h.upper,h.tariff.unit]
  have hv := zero_le_one.trans hl.1
  refine (le_trans (le_of_eq (by unfold radius; ring))
    (mul_le_mul ht (mul_le_mul he hl.2 hv (exp_pos _).le)
      (mul_nonneg (rpow_nonneg ((exp_pos _).le.trans hs) _) hv) (exp_pos _).le)).trans ?_
  rw [← exp_add,← exp_add]
  exact (exp_le_exp.mpr (by linarith only [h.long])).trans h.largeSource

theorem opening (hs : exp (-E) ≤ σ) : exp (-M) ≤ σ^N := by
  have hn : 0 ≤ N := by linarith only [h.degree.large]
  refine le_trans ?_ (rpow_le_rpow (exp_pos _).le hs hn)
  rw [← exp_mul,exp_le_exp]
  linarith only [h.rate]

theorem trial (hx : exp (-(9/10*M)) ≤ ‖x‖) (hs : σ ∈ Icc (exp (-E)) 1)
    (hR : R ≤ reach σ) (hl : L ∈ Icc 1 (exp (M/4))) (hy : ‖x‖ ≤ L) :
    Trial F w G a q t (inside G x) (wall x) x σ L N K := by
  have hw := h.growth hs.1 hl
  have he := h.opening hs.1
  refine ⟨h.pair hx,h.tariff,⟨h.tariff.unit,⟨(exp_pos _).trans_le hs.1,hs.2⟩,hl.1⟩,
    h.degree,h.insertion.trans ((exp_le_exp.mpr (by linarith only [h.long])).trans he),
    h.tight.trans ?_,hw,hy,h.amplitude,h.screen _ hR _ (by linarith only [hl.1]) ?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he 3)
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith
  unfold radius at hw
  linarith only [hw,mul_nonneg (zero_le_one.trans (h.start.trans hR)) (zero_le_one.trans hl.1)]

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
