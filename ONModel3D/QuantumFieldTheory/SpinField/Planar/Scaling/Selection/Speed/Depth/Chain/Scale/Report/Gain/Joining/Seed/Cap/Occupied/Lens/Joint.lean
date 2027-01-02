module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Raw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Perform the two selections against the same bilinear readout.
Only the last step combines the selected ordinary words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open QFTInfra.Foundation (Point)
open Folded (Selected basic premium)
open Real (exp)

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r U R K s T : ℝ} {g h : Graph}
    {v : View F c r} {M m : Spherical.Projection.Registration.Model F}
    {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {C A Δ : ℝ}
    {H N P δ ε : ℝ}

local notation "F₁" => wider F U
local notation "χ" => AddMonoidHom.id ℝ
local notation "C₀" => m.cost*exp m.loss
local notation "a₀" => m.mark*exp m.loss
local notation "I₀" => initial (F₁) K (C₀) H N (a₀) P δ ε R
local notation "S₀" => Folded.side K R s v.pose

def linked (p : Grade.Raw l b η C A Δ) (v : View F c r) (g h : Graph) :=
  Mixed.Magnetic.Raw.joint p (pole true) (pole false) equator
    (affine ℝ v.pose (g.state v.axis b p.L p.D F))
    (affine ℝ v.pose (h.state v.axis b p.L p.D F))

set_option maxHeartbeats 1800000 in
theorem joint_bound (p : Grade.Raw l b η C A Δ) (hf : Fit F)
    (hu : F.protect ≤ U) (hd : 16*(U*F.period) ≤ M.guard) (hm : 2*m.guard ≤ U)
    (hc : Mixed.Pocket.Cost b p.L p.D (F₁) χ v.axis K (C₀) H N (a₀) P δ)
    (hε : 0 < ε)
    (hs : 0 ≤ s) (hr : s ≤ 1/8) (hs' : m.radius*s = 1) (ht : 0 ≤ T)
    (he : ∀ a : Graph, m.Valid a.point s Finset.univ a →
      |Mixed.Magnetic.Raw.globalAt p m a| ≤ T*m.price s a)
    (hg : Away v M U R g) (hh : Away v M U R h) :
    |linked p v g h| ≤ (I₀) g * ((I₀) h * (T *
      (premium m ((S₀) g) * premium m ((S₀) h)))) := by
  obtain ⟨O,h₁,h₂,ho,hf'⟩ := Folded.joint_table_raw (M := m) p (pole_norm true) (pole_norm false)
    equator_norm v.pose v.pose hf
  have h₃ := v.admitted_raw p hf hg.full.safety M.spacing hg.full.internal hg.clear
    (hf.pos.trans_le hu) hg.remote true
  have h₄ := v.admitted_raw p hf hh.full.safety M.spacing hh.full.internal hh.clear
    (hf.pos.trans_le hu) hh.remote false
  have hp := mul_nonneg ht (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le :
    0 ≤ premium m ((S₀) g) * premium m ((S₀) h))
  rw [linked,← ho _ _ h₃ h₄,← Real.norm_eq_abs]
  refine hg.select hf hu hd hc hε (O.flip (h.state v.axis b p.L p.D F))
    (fun x y he => h₁ x y he _) (mul_nonneg (initial_positive hc hε h R).le hp) ?_
  intro x hx
  rw [LinearMap.flip_apply,mul_left_comm]
  refine hh.select hf hu hd hc hε (O (b.state p.L p.D F x))
    (fun y z he => h₂ y z he _) (mul_nonneg (basic_pos m x).le hp) ?_
  intro y hy
  have ha := v.separated hm hg.safe hh.safe hg.remote hh.remote hx hy
  rw [hf' _ _ (v.visible hf hm hg.safe hg.remote hx true)
    (v.visible hf hm hh.safe hh.remote hy false) ha,Real.norm_eq_abs]
  exact selected_bound _ hf hm hc.width_pos hs hr hs' ht he hg hh hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
