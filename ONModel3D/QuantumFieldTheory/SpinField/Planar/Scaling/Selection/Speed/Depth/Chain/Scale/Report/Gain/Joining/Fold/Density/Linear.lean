module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Response
import Mathlib.Tactic.Ring

/-! The response is linear over the formal coefficient ring, including the contribution of the marginal and reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Finset PowerSeries WordJet Arm
open scoped Classical

variable {X : Type} [NormedAddCommGroup X]
    {p q : X → Direction} {ι : Type} {s : Finset ι} {f : ι → X → Direction}

variable {A : Type} (T : Profile.Panel A) (g : T.Test → X → Direction)

theorem leg_add (x : X) (h k : T.Test → Direction) (o : T.Ω) (i : T.I) :
    leg T g x (h+k) o i = leg T g x h o i + leg T g x k o i := by
  simp only [leg,logChange,Pi.add_apply]
  ring

theorem leg_scale (x : X) (h : T.Test → Direction) (r : Direction) (o : T.Ω) (i : T.I) :
    leg T g x (r • h) o i = r * leg T g x h o i := by
  simp only [leg,logChange,Pi.smul_apply,smul_eq_mul]
  ring

def linear (x : X) : (T.Test → Direction) →ₗ[Direction] Direction where
  toFun := pulse T g x
  map_add' h k := by
    unfold pulse
    rw [← sum_add_distrib]
    refine sum_congr rfl fun o _ => ?_
    simp only [leg_add,Pi.add_apply,add_mul,sum_add_distrib]
    ring
  map_smul' r h := by
    simp only [RingHom.id_apply,smul_eq_mul,pulse,leg_scale,Pi.smul_apply]
    rw [mul_sum]
    refine sum_congr rfl fun o _ => ?_
    simp only [mul_assoc,← mul_sum]
    ring

theorem pulse_sum (x : X) (s : Finset ι) (h : ι → T.Test → Direction) :
    pulse T g x (fun f => ∑ i ∈ s, h i f) = ∑ i ∈ s, pulse T g x (h i) := by
  have he : (fun f => ∑ i ∈ s, h i f) = ∑ i ∈ s, h i := by
    funext f
    rw [Finset.sum_apply]
  rw [he]
  exact map_sum (linear T g x) _ _

theorem pulse_sub (x : X) (h k : T.Test → Direction) :
    pulse T g x (h-k) = pulse T g x h - pulse T g x k :=
  map_sub (linear T g x) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
