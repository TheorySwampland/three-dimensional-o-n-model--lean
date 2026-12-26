module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand.Lattice

/-! Read all four sampled tests on their assigned finite sets.
The cell volume remains in each weight, and the common field
unit contributes exactly its fourth power. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical NonGaussian Scaling Scaling.Collision Split
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Bridge.Arm (labels_cons labels_nil)
open Replica.Free (Dose)

variable {S : LatticeFamily}

private def dose (P : Finset Site) (c : ℝ) (w : Site → ℝ) : Dose :=
  Finsupp.indicator P fun x _ => c * w x

private theorem dose_sum (P : Finset Site) (c : ℝ) (w F : Site → ℝ) :
    Cloud.sum (dose P c w) F = ∑ x ∈ P, c * w x * F x :=
  Finsupp.sum_indicator_index (s := P) (fun x => c * w x)
    (h := fun x a => a * F x) (fun _ _ => zero_mul _)

private theorem sample_eq (hS : IsRawField S) (z : UnitFn) (d : Spacing)
    (P : Finset Site) (f : RealTest) (hf : ∀ x ∉ P, weight d f x = 0) :
    Removal.sample hS z d f = Cloud.smear (dose P (z d).val (weight d f)) := by
  have hp (x : Site) : OrderedPhase.samplePoint (inverseMesh d) x = latticePoint d.val x :=
    samplePoint_inverseMesh d x
  have hs (x : Site) (hx : x ∉ P) : f (OrderedPhase.samplePoint (inverseMesh d) x) = 0 := by
    rw [hp]
    exact (mul_eq_zero.mp (hf x hx)).resolve_left (pow_ne_zero 3 d.property.ne')
  rw [Removal.sample_sum hS z d f P hs]
  refine Eq.trans ?_ (Finsupp.sum_indicator_index (s := P) (fun x => (z d).val * weight d f x)
    (h := fun x a => a • Removal.spin x) (fun _ _ => by ext σ; simp)).symm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weight,hp,mul_comm (d.val ^ 3) (z d).val,mul_assoc]

private theorem site_eq (ν : State) (x t u v : Site) :
    (siteMoment ν [x,t] [u,v]).re = U ν x t u v := by
  simp only [siteMoment_re,labels_cons,labels_nil,mul_one]
  rfl

theorem moment_read (ν : State) (hS : IsRawField S) (z : UnitFn) (j : ℕ)
    (P Q : Finset Site) (f g : Fin 2 → RealTest)
    (hf : ∀ l x, x ∉ P → weights j f l x = 0)
    (hg : ∀ l x, x ∉ Q → weights j g l x = 0) :
    (fourPoint (law ν S z (step j)) f g).re =
      (z (step j)).val^4 * reading ν P Q (weights j f) (weights j g) := by
  let c := (z (step j)).val
  let F (l : Fin 2) := dose P c (weights j f l)
  let G (l : Fin 2) := dose Q c (weights j g l)
  have hF (l : Fin 2) : Removal.sample hS z (step j) (f l) = Cloud.smear (F l) :=
    sample_eq hS z (step j) P (f l) (hf l)
  have hG (l : Fin 2) : Removal.sample hS z (step j) (g l) = Cloud.smear (G l) :=
    sample_eq hS z (step j) Q (g l) (hg l)
  rw [fourPoint_eq, ← Removal.sample_value ν hS z (step j)]
  simp only [List.map_cons,List.map_nil,hG,hF]
  change (Cloud.lattice ν [G 0,G 1] [F 0,F 1]).re = c^4 * _
  rw [Cloud.lattice_sample]
  simp only [G,F,Cloud.sample,dose_sum,site_eq,reading,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
end
