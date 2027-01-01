module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial denominator remains a lower bound on a positive segment. This turns a bound for the weighted difference into one for the actual reading. -/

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



structure Quotient (m : ℝ → ℝ) (K : ℝ) : Prop where
  unit : m 0 = 1
  lower : ∀ t ∈ Icc (0:ℝ) (1/2), 1 ≤ m t
  charge : ∀ t ∈ Icc (0:ℝ) (1/2), |m t - 1| ≤ K*t
  positive : 0 ≤ K

namespace Quotient

variable {m X Y : ℝ → ℝ} (h : Quotient m K)

include h

theorem bound (ht : t ∈ Icc (0:ℝ) (1/2)) : |m t| ≤ K+1 := by
  rw [abs_of_nonneg (zero_le_one.trans (h.lower t ht))]
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    ((h.charge t ht).trans (mul_le_of_le_one_right h.positive (by linarith only [ht.2]))))

theorem pull (hh : 0 ≤ H) (ht : t ∈ Icc (0:ℝ) (1/4))
    (hy : ∀ v ∈ Icc (0:ℝ) (1/2), Y v = X v * m v)
    (hx : |X 0| ≤ H) (hd : |Y t-Y 0| ≤ D*t) :
    |X t-X 0| ≤ (D+H*K)*t := by
  have hu : t ∈ Icc (0:ℝ) (1/2) := ⟨ht.1,by linarith only [ht.2]⟩
  have he : (X t-X 0)*m t = (Y t-Y 0) - X 0*(m t-1) := by
    rw [hy t hu,hy 0 (by norm_num),h.unit]
    ring
  refine (le_mul_of_one_le_right (abs_nonneg _) (h.lower _ hu)).trans ?_
  rw [← abs_of_nonneg (zero_le_one.trans (h.lower _ hu)),← abs_mul,he,add_mul,mul_assoc]
  refine (abs_sub ..).trans (add_le_add hd ?_)
  rw [abs_mul]
  exact mul_le_mul hx (h.charge _ hu) (abs_nonneg _) hh

theorem estimate (hv : Transfer a M L) (ha : 0 ≤ a) (hh : a ≤ H)
    (hy : ∀ v ∈ Icc (0:ℝ) (1/2), Y v = X v * m v) (hs : Series M Y)
    (hx : ∀ v ∈ Icc (0:ℝ) (1/2), |X v| ≤ H) (ht : t ∈ Icc (0:ℝ) (1/4)) :
    |X t-X 0| ≤ (L*(K+1)+K)*H*t := by
  have hp := ha.trans hh
  have he := hv (hh.trans (le_mul_of_one_le_left hp
    (le_add_of_nonneg_left h.positive))) hs (fun v hv => by
      rw [hy v hv,abs_mul,mul_comm]
      exact mul_le_mul (h.bound hv) (hx _ hv) (abs_nonneg _) (by linarith only [h.positive]))
    t ht
  exact (h.pull hp ht hy (hx 0 (by norm_num)) he).trans_eq (by ring)

end Quotient

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
