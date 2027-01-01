module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Drive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both bounds on the physical kernel now have the fourth inverse power of
the wall radius. -/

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

open Source.Insertion (drive)

def kernelCost (K A : ℝ) := K^2*legCost K A + 4*K^6

theorem kernelCost_nonneg (hK : 0 ≤ K) (hA : 1 ≤ A) : 0 ≤ kernelCost K A := by
  have hs := smallFee_nonneg hK hA
  unfold kernelCost legCost fieldFee toll
  positivity

theorem Pair.origin_price (h : Pair F w G a q t b d x) (hk : Tariff G K) :
    |Delay.raw F w 0 0 x| ≤ K^5*a*b^(-(4:ℝ)) := by
  have hf : Local G (Single.field F w 0 0 0) := by
    rw [field_eq]
    exact profile_local G h.outer ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
  change |drive F (Single.field F w 0 0 0) (Single.length 0 0 0) x *
    Single.legMean F w.u (Single.field F w 0 0 0) (Single.length 0 0 0) x| ≤ _
  rw [abs_mul]
  exact (mul_le_mul (absolute hk hf _ _) (h.zero_leg hk) (abs_nonneg _) (sq_nonneg _)).trans_eq
    (by ring)

theorem Trial.kernel (h : Trial F w G a q t b d x σ L N K)
    (hv : v ∈ Icc (0:ℝ) 1) (ht : v ≤ σ*L^2) (hs : σ*L^2 ≤ 1/2)
    (ha : Modulus (8*N) A) (hA : 1 ≤ A) :
    |Delay.raw F w v σ x - Delay.raw F w 0 0 x| ≤
      kernelCost K A*a*decay σ L*b^(-(4:ℝ)) := by
  let Y := fun v σ => drive F (Single.field F w v σ 0) (Single.length v σ 0) x
  let Z := fun v σ => Single.legMean F w.u (Single.field F w v σ 0) (Single.length v σ 0) x
  have hf : Local G (Single.field F w v σ 0) := by
    rw [field_eq]
    exact profile_local G h.outer hv ⟨h.strip.curvature.1.le,h.strip.curvature.2⟩
  have hi : |Y v σ| ≤ K^2 := absolute h.cost hf _ _
  have hj : |Z 0 0| ≤ a*K^3*b^(-(4:ℝ)) := h.zero_leg h.cost
  have he : |Y v σ-Y 0 0| ≤ 4*K^3*decay σ L := h.drive_change hv ht hs
  have hl : |Z v σ-Z 0 0| ≤ legCost K A*a*decay σ L*b^(-(4:ℝ)) := h.leg hv ht ha hA
  change |Y v σ*Z v σ-Y 0 0*Z 0 0| ≤ _
  rw [show Y v σ*Z v σ-Y 0 0*Z 0 0 =
    Y v σ*(Z v σ-Z 0 0)+(Y v σ-Y 0 0)*Z 0 0 by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hi hl (abs_nonneg _) (sq_nonneg _))
    (mul_le_mul he hj (abs_nonneg _) ((abs_nonneg _).trans he))).trans_eq
      (by unfold kernelCost; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
