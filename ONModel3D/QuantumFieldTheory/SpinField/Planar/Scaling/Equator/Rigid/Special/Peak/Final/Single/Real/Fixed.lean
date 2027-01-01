module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Station
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed separation the corrected reading and a point are paid independently. The size bound does not depend on the location of the distant point. -/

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

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
open Source.Representation.Wall (width δ μ span)
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}

def singleCost (s : Schedule ν B) := s.full * (reach s.T)^(-(4:ℝ))

def farCost (s : Schedule ν B) (C : ℝ) :=
  (s.N+1)*singleCost s*(Wall.pointFee s.P C/fixed s.T)

theorem single_nonneg (s : Schedule ν B) : 0 ≤ singleCost s :=
  mul_nonneg s.full_nonneg (rpow_nonneg (reach_pos s.T).le _)

namespace Station

variable (h : Station F s n m k a q t l u C J E)
include h

theorem single (hf : PositiveSource f B) (hh : Regular s f)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) :
    Paid (F.region 0 (fixed s.T)) (F.site f)
      (Cloud.leg F a u 0 f ω) (singleCost s) := by
  have hi := fixed_small s.T
  have hr := regular hh h.holder
    (show 34*reach s.T ≤ 1 by linarith only [hi,reach_le s.T])
  exact (Source.Expansion.comparison h.slice h.mesh.base (Wall.ratio s.T (span s.T/2))
    (by change 8*fixed s.T ≤ 1; linarith only [hi,fixed_pos s.T]) s.exponent h.slow s.edge s.pos hf s.holder
    (by rw [Frame.position_zero]; exact hr) hc ⟨h.lower,h.small⟩).1

theorem mean (hf : PositiveSource f B) (hh : Regular s f)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) :
    |F.mean f (F.insert u 0 f ω)| ≤ singleCost s*a := by
  have he := Frame.paid_mean s.P.free h.ready.smooth hf.toCompactSource hf.nonneg
    (h.single hf hh hc)
  rwa [Cloud.leg,Source.Insertion.mean_smul,← div_eq_inv_mul,abs_div,
    abs_of_pos h.slice.size,div_le_iff₀ h.slice.size] at he

theorem pair_fixed (hf : PositiveSource f B) (hh : Regular s f)
    (hc : |F.correction 1 0 ω/a| ≤ s.D) (hx : span s.T ≤ ‖x‖) :
    |F.mean f (F.insert u 0 f ω * F.point x)| ≤ farCost s C*a := by
  have hi := h.room_left.trans (h.small.trans (reach_le s.T))
  have hz := h.sensor.offset x
  have he := (abs_norm_sub_norm_le ..).trans hz
  have hj : 10000000 * fixed s.T ≤ ‖F.position (siteAt F x)‖ := by
    have hu := h.small.trans (reach_le s.T)
    unfold fixed δ at hu ⊢
    linarith only [hx,(abs_le.mp he).2,hu,h.mesh.size,h.ready.smooth]
  have hg : F.ρ ≤ fixed s.T := h.sensor.ready.radius.trans (h.sensor.ready.room.trans hi)
  have hv := mul_le_mul_of_nonneg_right hg (exp_pos F.t).le
  have hd := Frame.pairing s.P.free h.ready.smooth hf.toCompactSource hf.nonneg h.separation
    (h.threshold.trans hv) (h.ready.large.trans hv) hj
  have hy := h.sensor.paid hf hz hi (by linarith only [fixed_small s.T,fixed_pos s.T])
  have hm := hd.joint (h.single hf hh hc) hy
  rwa [Cloud.leg,smul_mul_assoc,Source.Insertion.mean_smul,← div_eq_inv_mul,abs_div,
    abs_of_pos h.slice.size,div_le_iff₀ h.slice.size] at hm

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
