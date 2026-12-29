module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Polynomial

/-! Synchronous insertion acts linearly on the response of
a centered angle test. The vacuum row drops out before the source
is summed or rescaled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (Charge)
open NonGaussian.Dipole (corr corr_inv)
open scoped Topology

namespace Compute
variable {G : Type} [CommGroup G] (c v : G → ℝ) (P Q r s : G)

theorem triple_pair : triple c P Q r = pair (pair c P) Q r := by
  simp only [triple,pair,mul_assoc,div_eq_mul_inv,mul_inv_rev,
    mul_left_comm,mul_comm,inv_inv]
  ring

def response (Q r s : G) : (G → ℝ) →ₗ[ℝ] ℝ where
  toFun v := (pair v Q r * c s + pair v Q s * c r -
    v r * pair c Q s - v s * pair c Q r) / 2
  map_add' u v := by simp only [pair,Pi.add_apply]; ring
  map_smul' a v := by simp only [pair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem evaluation : response c Q r s (pair c P) = entry c P Q r s := by
  rw [entry,triple_pair,triple_pair]
  rfl

theorem centered : response c Q r s c = 0 := by
  change (pair c Q r * c s + pair c Q s * c r -
    c r * pair c Q s - c s * pair c Q r) / 2 = _
  ring

theorem base (hc : c 1 = 1) (hv : v 1 = 0) : response c Q 1 1 v = v Q := by
  change (pair v Q 1 * c 1 + pair v Q 1 * c 1 -
    v 1 * pair c Q 1 - v 1 * pair c Q 1) / 2 = _
  simp only [hc,hv,pair,mul_one,div_one]
  ring

theorem diagonal :
    response c Q r r v = pair v Q r * c r - v r * pair c Q r := by
  change (pair v Q r * c r + pair v Q r * c r -
    v r * pair c Q r - v r * pair c Q r) / 2 = _
  ring

variable {I : Type} [Fintype I]

def first (Q : G) (p : I → G) (a : I → ℝ) :=
  ∑ i, a i • response c Q (p i) (p i)

def second (Q : G) (p : I → G) (a : I → ℝ) :=
  ∑ i, ∑ j, (a i * a j) • response c Q (p i*p j) (p i/p j)

def form (Q : G) (p : I → G) (a : I → ℝ) (t : ℝ) :=
  response c Q 1 1 + (2*t) • first c Q p a + t^2 • second c Q p a

theorem form_eval (p : I → G) (a : I → ℝ) (t : ℝ) :
    form c Q p a t (pair c P) = entry c P Q 1 1 +
      2*t * (∑ i, a i * entry c P Q (p i) (p i)) +
      t^2 * (∑ i, ∑ j, a i*a j * entry c P Q (p i*p j) (p i/p j)) := by
  simp only [form,first,second,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    smul_eq_mul,evaluation]

theorem form_vacuum (p : I → G) (a : I → ℝ) (t : ℝ) : form c Q p a t c = 0 := by
  simp [form,first,second,LinearMap.sum_apply,centered]

end Compute

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica
end
