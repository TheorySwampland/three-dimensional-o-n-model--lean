module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Reference
import Mathlib.Tactic.Ring

/-! The same changed test enters the marked numerator, its marginal and the two-point reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Finset PowerSeries WordJet Arm
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p q : X → Direction} {ι : Type} {s : Finset ι} {f : ι → X → Direction}

private theorem quotient (m r a b c d : Direction) (hm : constantCoeff m ≠ 0)
    (hu : constantCoeff (m*r) ≠ 0) :
    -((m*r)⁻¹ * (a*r + m*(r*b)) * (m*r)⁻¹) * c + (m*r)⁻¹ * d =
      (m*r)⁻¹ * d - (m*r)⁻¹ * c * (m⁻¹*a + b) := by
  have h : (m*r)⁻¹ * (a*r + m*(r*b)) = m⁻¹*a + b := by
    calc
      _ = (m*r)⁻¹ * ((m*r) * (m⁻¹*a + b)) := by
        rw [mul_add,mul_add,show m*r*(m⁻¹*a) = m*m⁻¹*(a*r) by ring,
          PowerSeries.mul_inv_cancel _ hm,one_mul]
        ring
      _ = _ := by rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hu,one_mul]
  rw [h]
  ring

theorem tangent_quotient {v : X → Direction} (hp : Graded p) (hq : Graded q)
    (hv : Graded v) (hp' : ∀ z, coeff 0 (p z) = 1) (hq' : ∀ z, coeff 0 (q z) = 1)
    (x y : X) :
    tangent (fun z => (p z * referenceRoot (q z))⁻¹ * v z) x y =
      (p x * referenceRoot (q x))⁻¹ * tangent v x y -
        (p x * referenceRoot (q x))⁻¹ * v x *
          ((p x)⁻¹ * tangent p x y + C (1/2:ℝ) * ((q x)⁻¹ * tangent q x y)) := by
  have hm (z) : constantCoeff (p z) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hp']
  have hu (z) : constantCoeff (p z * referenceRoot (q z)) ≠ 0 := by
    rw [map_mul,hm,one_mul,← coeff_zero_eq_constantCoeff_apply,referenceRoot_unit (hq' z)]
    exact one_ne_zero
  have hr := hq.root hq'
  rw [tangent_mul (hp.mul hr).inv hv,tangent_inv (hp.mul hr) hu,tangent_mul hp hr,
    tangent_root hq hq']
  exact quotient _ _ _ _ _ _ (by rw [hm]; exact one_ne_zero) (hu x)

variable {A : Type} (T : Profile.Panel A) (g : T.Test → X → Direction)

def logChange (p : X → Direction) (x : X) (h : Direction) :=
  (Profile.unitSeries p x)⁻¹ * (C (Profile.base p)⁻¹ * h)

def leg (x : X) (h : T.Test → Direction) (o : T.Ω) (i : T.I) :=
  (Profile.unitSeries (g (T.marginal o i)) x *
    referenceRoot (Profile.unitSeries (g (T.pair i)) x))⁻¹ *
    (C (T.scale g o i) * h (T.marked o i)) -
  T.leg g o i x * (logChange (g (T.marginal o i)) x (h (T.marginal o i)) +
    C (1/2:ℝ) * logChange (g (T.pair i)) x (h (T.pair i)))

theorem tangent_leg (hg : ∀ f, Graded (g f)) (o : T.Ω) (i : T.I) (x y : X) :
    tangent (T.leg g o i) x y = leg T g x (fun f => tangent (g f) x y) o i := by
  unfold Profile.Panel.leg
  rw [tangent_quotient (Profile.unit_graded (hg _)) (Profile.unit_graded (hg _))
    ((Graded.constant _).mul (hg _)) (Profile.unit_zero (hg _)) (Profile.unit_zero (hg _)),
    tangent_mul (Graded.constant _) (hg _),tangent_const,zero_mul,zero_add,
    tangent_unit (hg _),tangent_unit (hg _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
