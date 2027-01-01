module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The truncation radius grows faster than the observed radius. The dose pays
for that growth while retaining almost a full power of the curvature. -/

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

def radius (σ L : ℝ) := 6*reach σ*(8*L)
def decay (σ L : ℝ) := σ^(15/16:ℝ)*L^5
def toll (K : ℝ) := 4096*K^2*192^5

structure Strip (K σ L : ℝ) : Prop where
  size : 1 ≤ K
  curvature : σ ∈ Ioc (0:ℝ) 1
  length : 1 ≤ L

namespace Strip

variable (h : Strip K σ L)
include h

theorem larger : L ≤ radius σ L := by
  unfold radius
  have hi := le_mul_of_one_le_left (zero_le_one.trans h.length) (reach_large h.curvature)
  linarith only [hi,h.length]

theorem wide : 1 ≤ radius σ L := h.length.trans h.larger

theorem height : σ*L^2 ≤ decay σ L :=
  mul_le_mul (self_le_rpow_of_le_one h.curvature.1.le h.curvature.2 (by norm_num))
    (pow_le_pow_right₀ h.length (by norm_num)) (sq_nonneg _) (rpow_nonneg h.curvature.1.le _)

theorem small : σ ≤ decay σ L :=
  (le_mul_of_one_le_right h.curvature.1.le (one_le_pow₀ h.length)).trans h.height

theorem fee :
    σ^(-(1/64:ℝ)) * dose K σ (radius σ L) ≤ toll K * decay σ L := by
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (reach_scale h.curvature) (by
      have := zero_le_one.trans h.length
      positivity : 0 ≤ L^5)) (by unfold toll; positivity : 0 ≤ toll K)
  refine le_trans (le_of_eq ?_) hh
  unfold dose radius toll
  ring

theorem full : dose K σ (radius σ L) ≤ toll K * decay σ L := by
  have hp := zero_le_one.trans h.length
  have hi := zero_le_one.trans (reach_large h.curvature)
  have hs := h.curvature.1
  exact (le_mul_of_one_le_left (by unfold dose radius; positivity)
    (one_le_rpow_of_pos_of_le_one_of_nonpos hs h.curvature.2 (by norm_num))).trans h.fee

theorem active (hh : dose K σ (radius σ L) ≤ 1/4) : σ*(reach σ*(8*L))^2 ≤ 1 := by
  have hs := h.curvature.1
  have hp := zero_le_one.trans h.length
  have hr := zero_le_one.trans (reach_large h.curvature)
  have hv : 1 ≤ 4*radius σ L := by linarith only [h.wide]
  have hk : 1 ≤ 4096*K^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.size)
  refine le_trans ?_ (hh.trans (by norm_num))
  unfold dose
  apply mul_le_mul (le_mul_of_one_le_left hs.le hk) _ (sq_nonneg _) (by positivity)
  refine le_trans ?_ (pow_le_pow_right₀ hv (by norm_num : 2 ≤ (5:ℕ)))
  exact pow_le_pow_left₀ (by positivity) (by unfold radius; linarith only [mul_nonneg hr hp]) _

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
