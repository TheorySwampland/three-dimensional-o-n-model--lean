module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Sum

/-! The error of the field recurrence is exactly the polynomial
of the individual errors at the lower degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Finset Reference
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p z : Letters A} {m s N : ℕ} {K : Channel (width m) A}

def residual (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (ht : K.push p = z)
    (H G Z : Layers A) : Hilbert z :=
  summed z G - (advance hh hp ht (summed p H) + summed z Z)

variable {κ : ℝ} {q : ℕ → Letters A} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hq : ∀ i, Lower (q i) κ} {i : ℕ}
    {Y : Jet.Field q} {F : Jet.Law A s}

theorem forward (hh : Homogeneous (q i)) (ht : K.push (q i) = q (i+1))
    (h : ∀ n < N, Converges (q i) (Jet.layers hκ hq Y n i) (Y n i) ∧
      Converges (q (i+1)) (Jet.layers hκ hq Y n (i+1)) (Y n (i+1)) ∧
      Converges (q (i+1)) (Jet.source hc hκ hq Y F n i).1
        (summed (q (i+1)) (Jet.source hc hκ hq Y F n i).1)) (t : ℝ) :
    residual hh (positive (hq i) hκ) ht (field hκ hq Y N t i)
      (field hκ hq Y N t (i+1)) (force hc hκ hq Y F N t i).1 =
    ∑ n : Fin N, t^(n.val+1) • (Y n.val (i+1) -
      (advance hh (positive (hq i) hκ) ht (Y n.val i) +
        summed (q (i+1)) (Jet.source hc hκ hq Y F n.val i).1)) := by
  let a (n : Fin N) := t^(n.val+1)
  have h₁ := Converges.sum (fun n : Fin N => (h n.val n.isLt).1) a
  have h₂ := Converges.sum (fun n : Fin N => (h n.val n.isLt).2.1) a
  have h₃ := Converges.sum (fun n : Fin N => (h n.val n.isLt).2.2) a
  simp only [residual,field,force,Jet.curve,Prod.fst_sum,Prod.smul_fst]
  rw [h₁,h₂,h₃]
  simp only [a,map_sum,map_smul,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
