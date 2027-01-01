module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace the true uncut derivative and the magnetic count by
masked translations and dilations on the surrounding surface. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

variable {g : Gauge F.ν B} {Y : Observable} {a : Velocity} {A : Site → ℝ}

theorem paid_scale (h : Paid D A X L) (hb : |b| ≤ H) :
    Paid D A (b • X) (H*L) :=
  (h.smul b).mono (mul_le_mul_of_nonneg_right hb h.nonneg)

theorem paid_weight (h : Paid D A X L) (he : Paid D A (X-Y) K)
    (hb : |b| ≤ H) (hv : |v-b| ≤ H*ρ) :
    Paid D A (v • X - b • Y) (H*ρ*L + H*K) := by
  have hp := paid_scale h hv
  rw [sub_smul] at hp
  have hq := paid_scale he hb
  rw [smul_sub] at hq
  exact hp.trans hq

theorem paid_three {Z : Fin 3 → Observable} (h : ∀ j, Paid D A (Z j) L) :
    Paid D A (∑ j, Z j) (3*L) := by
  rw [Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).mono (le_of_eq (by ring))

structure Contact (F : Frame) {B : ℝ} (g : Gauge F.ν B) (c : Costs F.ν)
    (U : Raw) (u r d L K : ℝ) : Prop where
  reach : Reach F g.price c u r d
  fine : Fine F g r
  laws : Laws F u U L c
  move : TranslatesPoint F u K

theorem Contact.replace_derivative (h : Contact F g c U u r d L K)
    (hf : PositiveSource f B) (z : Site) (hx : ‖x‖ ≤ F.ρ) (j : Fin 3) :
    Paid (F.region z d) (F.site f) (shift z (derivative F x j) -
      markedMap F r z f (F.translation u j * F.point x))
      (g.cost * r^(1/2:ℝ) + liftCost g.price * K) := by
  have hp := (h.fine.open_derivative hx hf z j).extend (F.region_mono z h.reach.grows)
  exact hp.trans (h.reach.translate hf z hx h.laws h.move j)

theorem Contact.replace_count (h : Contact F g c U u r d L K)
    (hf : PositiveSource f B) (z : Site) (hx : ‖x‖ ≤ F.ρ) :
    Paid (F.region z d) (F.site f) (F.count u • shift z (F.point x) -
      markedMap F r z f (F.flux u * F.point x))
      (c.first L * (g.cost * r^(3/2:ℝ)) +
        liftCost g.price * (c.first L * c.remainder u (d/64))) := by
  have hp := paid_scale ((h.fine.open_point hx hf z).extend (F.region_mono z h.reach.grows))
    h.laws.count.coefficient
  rw [smul_sub] at hp
  have he := h.reach.affine hf z hx h.laws.count
  change Paid _ _ (markedMap F r z f
    (F.flux u * F.point x - F.count u • F.point x)) _ at he
  rw [map_sub,map_smul] at he
  exact hp.trans he.symm

theorem Contact.replace_rotation (h : Contact F g c U u r d L K)
    (hf : PositiveSource f B) (z : Site) (hx : ‖x‖ ≤ F.ρ) (i j : Fin 3) :
    Paid (F.region z d) (F.site f) (markedMap F r z f (rotation F u i j * F.point x))
      (liftCost g.price * (c.first L * c.remainder u (d/64))) := by
  have he := h.reach.affine hf z hx (h.laws.rotate i j)
  rw [zero_smul,sub_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
