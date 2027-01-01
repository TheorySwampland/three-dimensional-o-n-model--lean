module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the screened readings on a compact affine line. If the dose exceeds
the interpolation range, the target coefficient already pays the absolute bound. -/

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

def smallFee (K A : ℝ) := 2*outerFee K + lineCost K A*(1+toll K)
def fieldFee (K A : ℝ) := smallFee K A + 8*K^3*toll K

theorem smallFee_nonneg (hK : 0 ≤ K) (hA : 1 ≤ A) : 0 ≤ smallFee K A := by
  have hp := zero_le_one.trans hA
  unfold smallFee outerFee lineCost toll
  positivity

namespace Trial

variable (h : Trial F w G a q t b d x σ L N K)
include h

theorem compactLine (hv : v ∈ Icc (0:ℝ) 1) (ht : v ≤ σ*L^2) :
    Dose F G K (radius σ L) v σ := by
  have hi := h.strip.larger
  have hu := zero_le_one.trans h.strip.length
  exact ⟨h.cost,h.strip.wide,hv,h.strip.curvature,ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu (by linarith only [hi,hu] : L ≤ 4 * radius σ L) _)
      h.strip.curvature.1.le)⟩

theorem close (hv : v ∈ Icc (0:ℝ) 1) (ht : v ≤ σ*L^2) (ha : Modulus (8*N) A)
    (hA : 1 ≤ A) (hh : dose K σ (radius σ L) ≤ 1/4) :
    |reading F w a x (Single.field F w v σ 0) - reading F w a x (Single.field F w 0 0 0)| ≤
      smallFee K A * decay σ L * b^(-(4:ℝ)) := by
  have hp := h.pos
  have hK := h.cost.pos
  have hA' := zero_lt_one.trans_le hA
  have hl := h.compactLine hv ht
  have hv' : F.ρ ≤ 1 := by
    linarith only [h.prepared.radius,h.prepared.room,h.prepared.small]
  have hs := hl.line ⟨h.prepared.smooth,hv'⟩ h.prepared.time
  have hi := h.increment h.cost h.aperture h.strip.curvature h.leftMargin h.rightMargin
    hs ha hA ⟨hl.pos.le,hh⟩
  rw [hl.full,← flat F (radius σ L)] at hi
  have h₁ := h.restrict hv ⟨h.strip.curvature.1.le,h.strip.curvature.2⟩ (h.strip.active hh)
  have h₂ := h.restrict (v := 0) (τ := 0) ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
    (by rw [zero_mul]; exact zero_le_one)
  rw [abs_sub_comm] at h₂
  have he := add_le_add h.strip.small h.strip.fee
  rw [← one_add_mul] at he
  have hj := hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by unfold lineCost; positivity)) (by positivity))
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁
    ((abs_sub_le _ _ _).trans (add_le_add hj h₂))).trans_eq (by unfold smallFee; ring))

theorem difference (hv : v ∈ Icc (0:ℝ) 1) (ht : v ≤ σ*L^2) (ha : Modulus (8*N) A)
    (hA : 1 ≤ A) :
    |reading F w a x (Single.field F w v σ 0) - reading F w a x (Single.field F w 0 0 0)| ≤
      fieldFee K A * decay σ L * b^(-(4:ℝ)) := by
  have hp := h.pos
  have hK := h.cost.pos
  have h₀ := smallFee_nonneg hK.le hA
  have h₁ := h.strip.curvature.1
  have h₂ := zero_lt_one.trans_le h.strip.length
  have hd : 0 ≤ decay σ L := by unfold decay; positivity
  rcases le_or_gt (dose K σ (radius σ L)) (1/4) with hh|hh
  · exact (h.close hv ht ha hA hh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by unfold toll; positivity)) hd) (by positivity))
  have hi := h.small_wall v σ hv ⟨h₁.le,h.strip.curvature.2⟩
  have hj := h.small_wall 0 0 ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
  refine (abs_sub ..).trans ((add_le_add hi hj).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold fieldFee
  linarith only [mul_nonneg h₀ hd,mul_le_mul_of_nonneg_left
    (hh.le.trans h.strip.full) (by positivity : 0 ≤ K^3)]

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
