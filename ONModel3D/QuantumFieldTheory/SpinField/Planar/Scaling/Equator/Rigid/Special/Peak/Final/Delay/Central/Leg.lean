module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Fixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restore the logarithmic length in the leg after changing its background.
The term inside the central cutoff vanishes at the observed point. -/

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

theorem Pair.flat_leg (h : Pair F w G a q t b d x) :
    Single.legMean F w.u (Single.field F w 0 0 0) (Single.length 0 0 0) x =
      a*reading F w a x (Single.field F w 0 0 0) := by
  have ha := h.chain.size
  have hu := h.prepared.positive.trans_le h.inner
  have he : Single.length 0 0 0 = 0 := by funext y; simp [Single.length,D,Q]
  rw [Single.legMean,cut_zero hu h.clear,zero_mul,sub_zero,he,reading,
    Source.Expansion.actual,Source.Cloud.leg,cov_smul,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

theorem Pair.zero_leg (h : Pair F w G a q t b d x) (hk : Tariff G K) :
    |Single.legMean F w.u (Single.field F w 0 0 0) (Single.length 0 0 0) x| ≤
      a*K^3*b^(-(4:ℝ)) := by
  rw [h.flat_leg,abs_mul,abs_of_pos h.chain.size,mul_assoc]
  have hK := hk.pos
  refine mul_le_mul_of_nonneg_left ((h.bound hk ?_).trans ?_) h.chain.size.le
  · rw [field_eq]
    exact profile_local G h.outer ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge h.pos h.inside
    (by norm_num)) (by positivity)

def legCost (K A : ℝ) := K^5 + fieldFee K A

theorem Trial.leg (h : Trial F w G a q t b d x σ L N K)
    (hv : v ∈ Icc (0:ℝ) 1) (ht : v ≤ σ*L^2) (ha : Modulus (8*N) A) (hA : 1 ≤ A) :
    |Single.legMean F w.u (Single.field F w v σ 0) (Single.length v σ 0) x -
      Single.legMean F w.u (Single.field F w 0 0 0) (Single.length 0 0 0) x| ≤
        legCost K A*a*decay σ L*b^(-(4:ℝ)) := by
  have hp := h.pos
  have hk := h.cost.pos
  have hz := h.chain.size
  have hi := h.difference hv ht ha hA
  have hf : Local G (Single.field F w v σ 0) := by
    rw [field_eq]
    exact profile_local G h.outer hv ⟨h.strip.curvature.1.le,h.strip.curvature.2⟩
  have hj := h.shift_price h.cost hf hv (center v σ)
  rw [h.flat_leg]
  have he := mul_le_mul_of_nonneg_left hi hz.le
  have he' : |a*reading F w a x (Single.field F w v σ 0) -
      a*reading F w a x (Single.field F w 0 0 0)| ≤
      a*(fieldFee K A*decay σ L*b^(-(4:ℝ))) := by
    rw [← mul_sub,abs_mul,abs_of_pos hz]
    exact he
  refine (abs_sub_le _ _ _).trans ((add_le_add hj he').trans ?_)
  have h₀ := mul_le_mul
    (mul_le_mul_of_nonneg_left (ht.trans h.strip.height) (by positivity : 0 ≤ K^5*a))
    (rpow_le_rpow_of_exponent_ge hp h.inside (by norm_num : -(4:ℝ) ≤ -(31/8:ℝ)))
    (by positivity) (by have := hv.1.trans (ht.trans h.strip.height); positivity)
  unfold legCost
  linarith only [h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
