module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Omission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Channel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two coordinate projections of the actual joint experiment are its forward kernel and its Bayesian posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
variable {X Y Z A : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)

def jointWeight (p : Law X) (K : X → Law Y) (z : X × Y) := p.mass z.1 * (K z.1).mass z.2

theorem joint_positive (z : X × Y) : 0 < jointWeight p K z :=
  mul_pos (p.positive z.1) ((K z.1).positive z.2)

theorem left_sum {R : Type} [AddCommMonoid R] (x : X) (f : X × Y → R) :
    (∑ z : X × Y with z.1 = x, f z) = ∑ y, f (x,y) := by
  symm
  refine sum_bij' (fun y _ => (x,y)) (fun z _ => z.2) (fun _ _ => ?_)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun z hz => ?_) (fun _ _ => rfl)
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact Prod.ext (mem_filter.mp hz).2.symm rfl

theorem right_sum {R : Type} [AddCommMonoid R] (y : Y) (f : X × Y → R) :
    (∑ z : X × Y with z.2 = y, f z) = ∑ x, f (x,y) := by
  symm
  refine sum_bij' (fun x _ => (x,y)) (fun z _ => z.1) (fun _ _ => ?_)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun z hz => ?_) (fun _ _ => rfl)
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact Prod.ext rfl (mem_filter.mp hz).2.symm

theorem given_input (f : X × Y → Direction) (z : X × Y) :
    project univ (jointWeight p K) Prod.fst f z =
      ∑ y, C ((K z.1).mass y) * f (z.1,y) := by
  rw [project,mean,left_sum,left_sum]
  have hm : ∑ y, jointWeight p K (z.1,y) = p.mass z.1 := by
    simp only [jointWeight,← mul_sum,(K z.1).total,mul_one]
  rw [hm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc,← map_mul]
  change C ((p.mass z.1)⁻¹ * (p.mass z.1 * (K z.1).mass y)) * _ = _
  rw [inv_mul_cancel_left₀ (p.positive z.1).ne']

theorem given_output (f : X × Y → Direction) (z : X × Y) :
    project univ (jointWeight p K) Prod.snd f z =
      ∑ x, C ((p.posterior K z.2).mass x) * f (x,z.2) := by
  rw [project,mean,right_sum,right_sum]
  have hm : ∑ x, jointWeight p K (x,z.2) = (p.bind K).mass z.2 := by
    rw [Law.bind_mass]
    rfl
  rw [hm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,← map_mul,Law.posterior_mass,div_eq_inv_mul]
  rfl

theorem input_event (c : Y → Z) (z w : X × Y) :
    project univ (jointWeight p K) Prod.fst (cylinder (c ∘ Prod.snd) z) w =
      C ((K w.1).mean fun y => if c y = c z.2 then 1 else 0) := by
  rw [given_input,Law.mean,map_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [cylinder,Function.comp_apply,map_mul]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
