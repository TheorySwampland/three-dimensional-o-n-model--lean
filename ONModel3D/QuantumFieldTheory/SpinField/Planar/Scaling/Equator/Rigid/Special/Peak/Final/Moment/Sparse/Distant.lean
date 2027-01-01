module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the primitive guard in unnormalized coordinates at macroscopic separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


variable {U D p R E t n ε A : ℝ} {W : Source.Lattice.Window}
variable (s : Fee.Stage F S W M a q p D l b U ε)

include s

theorem distant (hr : 10^10 ≤ r) (hw : r ≤ 8*W.L) (hg : g.cost*10^33 ≤ r^ε) :
    Common F (r/10^8) ∧
      prediction F.A (Count.inner (exp F.t) (r/10^8)) ≤
        a*r^(2*ε)*(r^3)⁻¹ := by
  let t := r/10^8
  have ht : 1 ≤ t := by unfold t; linarith only [hr]
  have hv := s.observer (by linarith only [hr]) hw hg
  have h := hv.guard t ⟨by linarith only [ht],le_rfl⟩
  have ha := s.slice.size
  have he : a • (Source.Reference.scalar F a) = F.A :=
    smul_inv_smul₀ ha.ne' _
  have hc : Common F t := by
    refine ⟨h.1,he ▸ h.2.1.smul a,?_,?_,zero_lt_one.trans_le ht⟩
    · rw [← he]
      intro x y e
      exact congrArg (fun u : ℝ => a • u) (h.2.2.1 e)
    · have hj := s.fixed.ready
      exact hj.resolution.trans (by linarith only [hj.small,ht])
  refine ⟨hc,?_⟩
  have hp := hv.final
  rw [Source.Reference.scalar,prediction_smul,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at hp
  refine hp.trans_eq ?_
  rw [show -3+2*ε = 2*ε - (↑(3:ℕ):ℝ) by push_cast; ring,
    rpow_sub (by linarith only [hr] : 0 < r),rpow_natCast,div_eq_mul_inv,mul_assoc]

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
