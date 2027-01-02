module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Combine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the equatorial pole elected by the middle graph throughout both readings. Every letter is charged at the scale of its original exterior or of the middle graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (itemCost)
open Spherical.Mixed.Magnetic (slope)
open Spherical.Mixed.Magnetic.Raw (globalAt)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch.Cut (OpenAt)
open QFTInfra.Foundation (Point)
open Lens (Away View Reserve ticket stretch light initial_positive wider)
open Real (exp log)

variable {κ : Type} {F : Frame κ} {K ζ R r s : ℝ} {η : Wide} {c : Point 2}
    {M m : Model F} {U H N P T : ℝ}

def axis (M : Model F) (J : Graph) := common M.guard F.ratio.val J

theorem open_at (hh : 4*m.guard ≤ M.guard) {J : Graph}
    (hj : Folded.Full M J) : OpenAt m (axis M J) J := by
  have hd : 2 ≤ M.guard := by linarith only [hh,m.guard_pos]
  have hc := common_clear hj.safety hd F.ratio_ge hj.small
  intro i
  unfold axis
  linarith only [hc i,lower hh J i]

local notation "F₁" => wider F U
local notation "C₁" => m.cost*exp m.loss
local notation "a₁" => m.mark*exp m.loss

set_option maxHeartbeats 2000000 in
theorem combine [Fintype κ] {b : Book κ} {o : F.Tables} {l : Grade.Gain F o}
    {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    (v : View F c r) (hf : Fit F) (hu : F.protect ≤ U)
    (hd : 16*(U*F.period) ≤ M.guard) (hm : 2*m.guard ≤ U)
    (hc : Mixed.Pocket.Cost b p.L p.D (F₁) (AddMonoidHom.id ℝ) v.axis
      K (C₁) H N (a₁) P (slope F η)) (hζ : 0 < ζ) (h : Lens.Reserve F K m.loss ζ η)
    (hs : m.radius*(1/8) = 1) (ht : 0 ≤ T)
    (he : ∀ g : Graph, m.Valid g.point (1/8) Finset.univ g →
      |globalAt p m g| ≤ T*m.price (1/8) g)
    (hM : itemCost (F₁) K N (C₁) H P (a₁) (slope F η) m.loss (stretch F K) ≤ M.cost)
    (ha : m.mark ≤ M.mark) (hb : m.cost ≤ M.cost) (hR : r ≤ R)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1/8)
    {g u J : Graph} (hg : Away v M U R g) (hh : Away v M U R u) (hj : Folded.Full M J)
    (hx : Loose v M.guard U true J g) (hy : Loose v M.guard U false J u) :
    |joined p v J (axis M J) g u| ≤ T*ticket F K m.loss^2 * exp (ζ*log (R/r)) *
      (excess F ζ s * (light M ζ hζ).price s J) *
      ((light M ζ hζ).price R g * (light M ζ hζ).price R u) := by
  have hl : 4*m.guard ≤ M.guard := by
    linarith only [hm,hd,m.guard_pos,le_mul_of_one_le_right (hf.pos.trans_le hu).le F.period_gt.le]
  have hd' := joint_bound p hf hu hd hm hc h.positive (by norm_num : (0:ℝ) ≤ 1/8)
    le_rfl hs ht he hg hh (full hl hj) (chosen ..) (open_at hl hj)
    (hx.lowered hl) (hy.lowered hl)
  refine (Lens.pair hd' (mul_nonneg ht (m.price_pos _ _).le)
    (h.spend hc hζ v hR g hM ha) (h.spend hc hζ v hR u hM ha)
    (mul_nonneg (initial_positive hc h.positive u R).le (Real.exp_pos _).le)
    (Real.exp_pos _).le ((light M ζ hζ).price_pos _ _).le).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg ((light M ζ hζ).price_pos _ _).le
    ((light M ζ hζ).price_pos _ _).le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (middle hζ hs₀ hs₁ hb ha (by linarith only [h.marks,h.positive]) J) (by positivity))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
