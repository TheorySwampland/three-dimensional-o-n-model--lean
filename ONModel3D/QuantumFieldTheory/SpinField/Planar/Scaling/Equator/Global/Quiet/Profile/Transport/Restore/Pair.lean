module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Restore.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same point regularization before and after blanking the source.
Past the separating wall one factor is the opening error. -/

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

open Rigid.Special.Final.Single (Points)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {n : ℕ} {N R : ℝ}

def probePair (F : Frame) (f : Point 2 → ℝ) (x : Point 2) :=
  F.mean f (F.point 0 * F.point x)

def firstPair (F : Frame) (u : ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  F.mean f (F.mask u 0 f (F.point 0) * F.point x)

theorem points (h : Fine F g u) : Points F g.price g.C := by
  have h₁ := h.ready
  have h₂ : 2*g.price.U*F.ρ ≤ g.factor*F.ρ :=
    mul_le_mul_of_nonneg_right (le_max_left ..) h.smooth.le
  refine ⟨⟨h.time,h.smooth,h₁.fine,?_,by linarith only [h₂,h₁.small]⟩,
    g.n,g.sensor,((le_max_right ..).trans (le_max_left ..)).trans h.bound⟩
  linarith only [mul_le_mul_of_nonneg_right g.price.spin.size h.smooth.le,h.smooth]

theorem firstPair_eq (hf : PositiveSource f B) (hρ : 0 < F.ρ) (u : ℝ) (x : Point 2) :
    firstPair F u f x = (F.mass (F.blank u 0 f) / F.mass f) * probePair F (F.blank u 0 f) x := by
  have he := mask_mean hρ hf.toCompactSource u (F.point 0) (F.point x)
  rw [read,read,mul_comm (F.point x),mul_comm (F.point x)] at he
  exact he

theorem near_pair (h : Fine F g u) (hf : PositiveSource f B) (hs : Shield.Separation N n)
    (hn : (n:ℝ) ≤ F.ρ*exp F.t) (hx : x ≠ 0) :
    |probePair F f x| ≤ Points.pairCost g.price g.C N*(1+‖x‖^(-(2:ℝ))) ∧
    |firstPair F u f x| ≤ Points.pairCost g.price g.C N*(1+‖x‖^(-(2:ℝ))) := by
  have hp := points h
  refine ⟨hp.pair hs hn hf hx,?_⟩
  have hv := hf.blank F u 0
  have h₁ : 0 < F.mass f := Rigid.Special.Source.Insertion.mass_pos
    (Frame.covered_weight h.smooth hf.toCompactSource)
  have h₂ : 0 < F.mass (F.blank u 0 f) := Rigid.Special.Source.Insertion.mass_pos
    (Frame.covered_weight h.smooth hv.toCompactSource)
  have hm := Frame.mass_mono g.price.free h.smooth hv.toCompactSource hf.toCompactSource hv.nonneg
    (Frame.blank_le hf.nonneg F u 0)
  rw [firstPair_eq hf h.smooth,abs_mul,abs_of_pos (div_pos h₂ h₁)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one h₁).mpr hm)).trans (hp.pair hs hn hv hx)

def pointGap (g : Gauge ν B) (N u : ℝ) :=
  (N+1)*(g.cost*u^(3/2:ℝ))*(g.cost*u^(-(3/4:ℝ)))

theorem far_pair (h : Fine F g u) (hf : PositiveSource f B) (hs : Shield.Separation N n)
    (hn : (n:ℝ) ≤ F.ρ*exp F.t) (hx : 10^8*u ≤ ‖x‖) :
    |probePair F f x-firstPair F u f x| ≤ pointGap g N u := by
  have hp := h.ready.radius.trans (h.ready.room.trans h.space)
  have hu := h.smooth.trans_le hp
  have h₀ : ‖(0 : Point 2)‖ ≤ F.ρ := by rw [norm_zero]; exact h.smooth.le
  let z := siteAt F x
  have hz : ‖x-F.position z‖ ≤ F.ρ := (points h).offset x
  have hl := h.open_point h₀ hf 0
  rw [shift_zero] at hl
  have hr := h.point hz hf z
  rw [← Frame.point_shift,sub_add_cancel] at hr
  have he := (abs_norm_sub_norm_le x (F.position z)).trans hz
  have hd : 10000000*u ≤ ‖F.position z‖ := by linarith only [hx,hu,hp,(abs_le.mp he).2]
  have hm := mul_le_mul_of_nonneg_right hp (exp_pos F.t).le
  have ht := Frame.pairing g.price.free h.smooth hf.toCompactSource hf.nonneg hs
    (hn.trans hm) (h.ready.large.trans hm) hd
  have hv := ht.joint hl hr
  have hb := point_bounded (F := F) h.smooth (0:Point 2)
  have ha := mask_bounded h.smooth hf.toCompactSource u hb
  have hw := Frame.covered_weight h.smooth hf.toCompactSource
  rw [sub_mul,mean_sub (X := F.point 0*F.point x) (Y := F.mask u 0 f (F.point 0)*F.point x)
    hw (hb.mul hr.bounded) (ha.mul hr.bounded)] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
