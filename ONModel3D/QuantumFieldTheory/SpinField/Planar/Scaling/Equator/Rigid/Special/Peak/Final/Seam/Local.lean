module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Counter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Record the charges at the comparison radius, after restoring the observed scalar amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

def bulkFee (S : Scheme ν) (a u : ℝ) := 64^4*S.data.C*a*u^(-(4:ℝ))

def spinFee (S : Scheme ν) (u : ℝ) := 2*S.data.P.K*u^(-(3/4:ℝ))

theorem bare_local {P : Pricing F.ν B} (h : F.Ready P u) :
    Local F u F.bare (2*P.K*u^(-(3/4:ℝ))) := by
  have hp := h.point ⟨h.room,le_rfl⟩
  have hx := point_bounded h.smooth 0
  have hu := h.positive
  have hk := P.spin.positive
  have hh := mul_le_mul_of_nonneg_left
    (div_le_one_of_le₀ (h.radius.trans h.room) hu.le) hk.le
  have hj := hp.2.1.trans (mul_le_mul_of_nonneg_right hh (rpow_nonneg hu.le _))
  have hi := prediction_add_le hx ((hx.sub F.bare_bounded).smul (-1))
    (Count.inner (exp F.t) u)
  rw [prediction_smul,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg,
    sub_sub_cancel] at hi
  exact ⟨F.bare_bounded,F.bare_support _,by linarith only [hi,hj,hp.2.2]⟩

namespace Receiver

variable (h : Receiver F w S a q M l s)
include h

theorem local_bulk (hu : l ≤ u) (he : 8*u ≤ 1) : Local F u F.A (bulkFee S a u) := by
  have ht := h.prepared.positive.trans_le hu
  have hp := (h.chain.chain S.data.T u ⟨hu,by linarith only [he]⟩ u
    ⟨le_rfl,by linarith only [ht]⟩).prepared
  refine ⟨hp.scalar.bounded,hp.inner_scalar,?_⟩
  have hh := rpow_le_rpow_of_exponent_ge ht (by linarith only [he])
    (neg_le_neg h.chain.power)
  have hk := S.cost
  have ha := h.chain.size
  have hi := hp.price.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  unfold bulkFee
  rw [rpow_neg ht.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < u^4)]
  rw [rpow_neg ht.le,rpow_one,← div_eq_mul_inv,le_div_iff₀ ht] at hi
  exact (le_of_eq (by ring)).trans hi

theorem local_spin (hu : l ≤ u) (he : 8*u ≤ 1) : Local F u F.bare (spinFee S u) :=
  bare_local (h.prepared.extend hu he)

end Receiver

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
