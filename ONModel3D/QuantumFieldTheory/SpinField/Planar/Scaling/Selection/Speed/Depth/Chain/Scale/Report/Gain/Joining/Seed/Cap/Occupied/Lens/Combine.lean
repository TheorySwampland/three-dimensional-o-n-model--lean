module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Joint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consolidate the two selected faces before fixing any
concrete constants of the exterior account. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (itemCost)
open Spherical.Mixed.Magnetic (slope)
open Spherical.Mixed.Magnetic.Raw (globalAt)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Real (exp log)

variable {κ : Type} {F : Frame κ} {K ζ R r : ℝ} {η : Wide} {c : Point 2}
    {M m : Model F} {U H N P T : ℝ}

theorem pair {a d x y L B t p q : ℝ}
    (h : L ≤ a*(d*(T*(x*y)))) (hT : 0 ≤ T)
    (h₁ : a*x ≤ B * exp (ζ/2*t) * p) (h₂ : d*y ≤ B * exp (ζ/2*t) * q)
    (hd : 0 ≤ d*y) (hb : 0 ≤ B) (hp : 0 ≤ p) :
    L ≤ T*B^2*exp (ζ*t)*(p*q) := by
  refine h.trans ?_
  calc
    _ = T * ((a*x)*(d*y)) := by ring
    _ ≤ T * ((B*exp (ζ/2*t)*p)*(B*exp (ζ/2*t)*q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hd (by positivity)) hT
    _ = _ := by rw [show ζ*t = ζ/2*t + ζ/2*t by ring,Real.exp_add]; ring

local notation "F₁" => wider F U
local notation "C₁" => m.cost*exp m.loss
local notation "a₁" => m.mark*exp m.loss

set_option maxHeartbeats 1600000 in
theorem combine [Fintype κ] {b : Book κ} {o : F.Tables} {l : Grade.Gain F o}
    {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    (v : View F c r) (hf : Fit F) (hu : F.protect ≤ U)
    (hd : 16*(U*F.period) ≤ M.guard) (hm : 2*m.guard ≤ U)
    (hc : Mixed.Pocket.Cost b p.L p.D (F₁) (AddMonoidHom.id ℝ) v.axis
      K (C₁) H N (a₁) P (slope F η)) (hζ : 0 < ζ) (h : Reserve F K m.loss ζ η)
    (hs : m.radius*(1/8) = 1) (ht : 0 ≤ T)
    (he : ∀ g : Graph, m.Valid g.point (1/8) Finset.univ g →
      |globalAt p m g| ≤ T*m.price (1/8) g)
    (hM : itemCost (F₁) K N (C₁) H P (a₁) (slope F η) m.loss (stretch F K) ≤ M.cost)
    (ha : m.mark ≤ M.mark) (hR : r ≤ R)
    {g u : Graph} (hg : Away v M U R g) (hh : Away v M U R u) :
    |linked p v g u| ≤ T*ticket F K m.loss^2 * exp (ζ*log (R/r)) *
      ((light M ζ hζ).price R g * (light M ζ hζ).price R u) := by
  refine pair (joint_bound p hf hu hd hm hc h.positive (by norm_num : (0:ℝ) ≤ 1/8)
    le_rfl hs ht he hg hh) ht (h.spend hc hζ v hR g hM ha) (h.spend hc hζ v hR u hM ha)
    ?_ (Real.exp_pos _).le ((light M ζ hζ).price_pos _ _).le
  exact mul_nonneg (initial_positive hc h.positive u R).le (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
