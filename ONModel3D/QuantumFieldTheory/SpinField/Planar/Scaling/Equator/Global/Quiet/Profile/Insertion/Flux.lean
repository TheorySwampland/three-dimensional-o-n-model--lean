module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Stress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The annular flux of the corrected lattice tensor has a bounded
coefficient relative to the central magnetic point. All nine entries
are charged on free walls, including the scalar correction. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical NonGaussian Set Real Stress.Fixed
open Selection.Observation.Estimate
open Discrete (Raw tensor vector)
open Selection.Speed (spacing)

structure Entries (R u P : ℝ) (T : Count.Table) : Prop where
  scalar : ∀ i j, IsScalarProbe (T i j)
  support : ∀ i j, DependsOn (T i j) (box (Count.inner R u) : Set Site)
  price : ∀ i j, u^3 * prediction (T i j) (Count.inner R u) ≤ P

namespace Frame

variable (F : Frame) {u P K H B e : ℝ} {T : Count.Table} {U : Raw}

theorem local_traction (E : Count.Estimate F.ν)
    (h : Edge H) (hH : 0 < H) (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (ht : Entries (exp F.t) u P T) {v : Fin 3 → Site → ℝ} (hB : 0 ≤ B)
    (hv : ∀ j z, ‖z‖ ≤ 33*(u*exp F.t) → |v j z| ≤ B*u) :
    Count.Local F.ν E.α (4096*Count.inner (exp F.t) u)
      (Count.traction (spacing F.t) (F.extent u) (F.clip u) v T) (9*(E.B*(Count.volumeCost*(H*B)*P))) := by
  let r := Count.inner (exp F.t) u
  let D := E.B*(Count.volumeCost*(H*B)*P)
  have hc (i j : Fin 3) : Count.Local F.ν E.α (4096*r)
      (Rigid.Special.WallFilter.Lattice.pair (F.extent u+1) (Count.commutator (spacing F.t) i (F.clip u) (v j)) (T i j)) D := by
    rw [F.surface_pair hu hR]
    refine (E.direct _ (Count.inner_bounds hR).1 (ht.scalar i j) (ht.support i j)).mono ?_
    refine mul_le_mul_of_nonneg_left ?_ E.positive.le
    have h₁ := Count.charge_le (f := Count.commutator (spacing F.t) i (F.clip u) (v j)) (exp_pos F.t) hR (mul_nonneg hH.le hB)
      (fun _ hz => F.surface_bound h hH hu hR i (hv j) hz) (T i j)
    exact h₁.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (ht.price i j) (mul_nonneg Count.volumeCost_pos.le (mul_nonneg hH.le hB))))
  have h₁ := Count.Local.sum E.test Finset.univ (fun j _ =>
    Count.Local.sum E.test Finset.univ (fun i _ => hc i j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₁
  rw [show 9*(E.B*(Count.volumeCost*(H*B)*P)) = 3*(3*D) by unfold D; ring]
  exact h₁

theorem corrected_entries (p : Count.Prepared (exp F.t) u P e F.A F.defect)
    (ht : Ward.price₃ U (log (u/64)+F.t) ≤ K)
    (hU : ∀ i j, IsScalarProbe (fun σ => U σ i j))
    (hs : ∀ i j, DependsOn (fun σ => U σ i j) (box (Count.inner (exp F.t) u) : Set Site)) :
    Entries (exp F.t) u (64^3*K+P) (Count.corrected (spacing F.t) U F.A) := by
  refine ⟨?_,?_,Count.corrected_budget p.radius.1 ht (fun i j => (hU i j).bounded)
    p.scalar.bounded p.price⟩
  · intro i j
    have h : IsScalarProbe (tensor (spacing F.t) U i j) := (hU i j).smul _
    unfold Count.corrected
    split
    · exact h.add (p.scalar.smul _)
    exact h.add .zero
  intro i j σ τ h
  have h₁ : tensor (spacing F.t) U i j σ = tensor (spacing F.t) U i j τ :=
    congrArg ((spacing F.t).val⁻¹^3 • ·) (hs i j h)
  simp only [Count.corrected,Pi.add_apply,h₁]
  split
  · rw [Pi.smul_apply,Pi.smul_apply,p.inner_scalar h]
  rfl

theorem flux_bound (E : Count.Estimate F.ν) (h : Edge H) (hH : 0 < H)
    (hu : 0 < u) (hR : 128 ≤ u*exp F.t) (hT : ∀ σ, (U σ).trace = 0)
    (hv : F.V = vector (spacing F.t) U)
    (ht : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A)) :
    Count.Local F.ν E.α (4096*Count.inner (exp F.t) u) (F.flux u)
      (9*(E.B*(Count.volumeCost*(H*33)*P))) := by
  have hd (j : Fin 3) (z : Site) (hz : ‖z‖ ≤ 33*(u*exp F.t)) :
      |Count.dilation (exp F.t) j z| ≤ 33*u := by
    have hp : ‖F.position z‖ ≤ 33*u := by
      rw [position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
      exact hz
    exact (show |F.position z j| ≤ ‖F.position z‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) j).trans hp
  have hh := F.local_traction E h hH hu hR ht (v := Count.dilation (exp F.t)) (by norm_num : (0:ℝ) ≤ 33) hd
  rw [Count.corrected_flux (F.clip_cut hu).support hT] at hh
  rw [flux,defect,hv]
  exact hh

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
