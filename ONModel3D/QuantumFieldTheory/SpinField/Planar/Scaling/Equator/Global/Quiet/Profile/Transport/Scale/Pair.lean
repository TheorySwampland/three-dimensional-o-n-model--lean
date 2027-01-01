module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Holder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two different magnetic payments. In the central annulus the smoothed
point itself is charged at the local radius. Far away only the difference
between the full and blanked point is charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

variable {E : Engine F B} {y₀ : ℝ}
    {W₁ W₂ V₁ V₂ : Site → ℝ}

open Frame (Shell)
variable {Λ : Shell F.ν B κ} {σ ξ t s δ μ l α G₀ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)

def jointFee (Λ : Shell ν B κ) (J H₀ : ℝ) :=
  (Λ.D+1)*(Λ.P.magnetic*Shell.δ^(-(3/4:ℝ)))*(priceFactor Λ H₀*J)

def remoteFee (E : Engine F B) (Λ : Shell F.ν B κ) (J H₀ v q : ℝ) :=
  (Λ.D+1)*(E.g.cost*v^(3/2:ℝ))*(priceFactor Λ H₀*J*q^(-(49/16:ℝ)))

namespace Rule

variable (h : Rule E Λ M α J H₀)
include h

theorem joint_nonneg : 0 ≤ jointFee Λ J H₀ := by
  have h₁ := h.positive
  have h₂ := Λ.separate.pos
  have h₃ := Λ.P.magnetic_pos
  have h₄ := h.large
  have h₅ : 0 < Shell.δ := by unfold Shell.δ; norm_num
  unfold jointFee
  positivity

theorem remote_nonneg (hv : 0 < v) (hq : 0 < q) : 0 ≤ remoteFee E Λ J H₀ v q := by
  have h₁ := h.positive
  have h₂ := Λ.separate.pos
  have h₃ := E.g.positive
  have h₄ := h.large
  unfold remoteFee
  positivity

theorem near (hf : Regular B E.D M f ω) (hv : 0 < v)
    (hs : s ∈ Ioc (0:ℝ) 1) (hu : E.u ≤ Λ.μ*s) (hz : s ≤ ‖F.position z‖) :
    |partialRead F v E.u f ω (F.point 0) z| ≤ jointFee Λ J H₀*s^(-(31/8:ℝ)) := by
  have hg := hf.source.blank F v 0
  have hp := h.fixed_pair hg hs hu hz
  have ht := h.transfer hs hu hg ω (fun _ hy => local_modulus h hf hv hs hz hy)
  obtain ⟨_,_,_,_,hw⟩ := h.sample
  have hd := hu.trans (mul_le_mul_of_nonneg_right Λ.fraction.2 hs.1.le)
  have hh := (hw.ready.extend hd (local_radius hs).2.1).paid_magnetic hg 0
  rw [Frame.position_zero] at hh
  have hx := hp.joint hh ht
  rw [mul_comm (F.point 0)] at hx
  have hb : Bill F (F.blank v 0 f) (F.point 0) (F.insert E.u z (F.blank v 0 f) ω)
      ((Λ.D+1)*(Λ.P.magnetic*(Shell.δ*s)^(-(3/4:ℝ)))*(priceFactor Λ H₀*J*s^(-(49/16:ℝ)))) :=
    ⟨ht.bounded,hx⟩
  refine (hb.restore E.g.price.free h.valid.fine.smooth hf.source).bound.trans ?_
  have he : Shell.δ > 0 := by unfold Shell.δ; norm_num
  have hn : s^(-(3/4:ℝ))*s^(-(49/16:ℝ)) ≤ s^(-(31/8:ℝ)) := by
    rw [← rpow_add hs.1]
    exact rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by norm_num)
  rw [mul_rpow he.le hs.1.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hn h.joint_nonneg)
  unfold jointFee
  ring

theorem remote (hf : Regular B E.D M f ω) (hv : E.d ≤ v) (hvq : v ≤ Shell.δ*q)
    (hq : q ∈ Ioc (0:ℝ) 1) (hu : E.u ≤ Λ.μ*q) (hz : q ≤ ‖F.position z‖) :
    |pointError F v E.u f ω z| ≤ remoteFee E Λ J H₀ v q := by
  have hp := h.fixed_pair hf.source hq hu hz
  have hm := h.valid.fine.extend hv ((mul_le_mul_of_nonneg_left hvq
    (by norm_num : (0:ℝ) ≤ 8)).trans (local_radius hq).2.1)
  have ha := hm.open_point (by rw [norm_zero]; exact hm.smooth.le :
    ‖(0:Point 2)‖ ≤ F.ρ) hf.source 0
  rw [shift_zero] at ha
  have hd := zero_le_one.trans h.valid.outer.unit
  have he := one_le_rpow_of_pos_of_le_one_of_nonpos hq.1 hq.2 (by norm_num : -(1/32:ℝ) ≤ 0)
  have ht := h.transfer hq hu hf.source ω (z := z) fun _ hy =>
    (hf.holder hd (shell_exp Λ).1.2 (hy.trans (test_width Λ hq).1)).trans
      (mul_le_mul_of_nonneg_right (h.limit.trans (le_mul_of_one_le_right
        (zero_le_one.trans h.large) he)) (by positivity))
  rw [pointError,read,mul_comm]
  exact hp.joint (ha.extend (F.region_mono 0 hvq)) ht

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
