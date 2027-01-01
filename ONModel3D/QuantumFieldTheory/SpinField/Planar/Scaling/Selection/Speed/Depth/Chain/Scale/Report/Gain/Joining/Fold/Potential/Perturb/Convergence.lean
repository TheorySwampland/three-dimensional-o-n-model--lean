module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Keep track of the limits of all field and source sums when adding the signed solution to the base jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Actual.Update (Layers vary)
open Actual.Update.Power (centralMap center)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s d n N k M : ℕ} {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

open Actual.Polynomial (nonlinear pieces)
open Actual.Jet (point)
open Meet.Reading (positive)
variable {p : ℕ → Letters A} {κ : ℝ} (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (Y : Jet.Field p) (F : Jet.Law A s) (V : Jet.Field p) (T : Jet.Law A s)

local notation "U₀" => point hκ hp Y F
local notation "V₀" => point hκ hp V T

open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier (advance)
open Actual.Polynomial (Converges residual)
open Meet.Reading (Hilbert)

theorem combine {H W : Layers A} {P Q : Hilbert q}
    (h : Converges q H P) (hw : Converges q W Q) (a : ℝ) :
    Converges q (H+a • W) (P+a • Q) := by
  unfold Converges at *
  refine (h.add (hw.const_smul a)).congr_fun fun i => ?_
  simp only [Pi.add_apply,Pi.smul_apply,← Meet.Correction.expand_apply,map_add,map_smul]

theorem series {s : ℕ} (u : ℕ → Pair A s)
    (h : ∀ i < N, Converges q (u i).1 (summed q (u i).1)) (t : ℝ) :
    Converges q (curve u N t).1 (summed q (curve u N t).1) := by
  have hh (i : Fin N) := h i.val i.isLt
  have he := hasSum_sum (s := univ) fun i _ => (hh i).const_smul (t^(i.val+1))
  simp only [curve,Prod.fst_sum,Prod.smul_fst]
  rw [Converges.sum hh (fun i => t^(i.val+1))]
  refine he.congr_fun fun i => ?_
  simp only [Finset.sum_apply,Pi.smul_apply,← Meet.Correction.expand_apply,map_sum,map_smul]

def column (i N : ℕ) (t : ℝ) :=
  curve (fun n => source hc hκ hp Y F V T n i) N t

theorem residual_eq [Nonempty A] {i : ℕ} (hh : Homogeneous (p i)) (ht : K.push (p i) = p (i+1))
    (h : ∀ n < N, Converges (p i) (Jet.layers hκ hp V n i) (V n i) ∧
      Converges (p (i+1)) (Jet.layers hκ hp V n (i+1)) (V n (i+1)) ∧
      Converges (p (i+1)) (source hc hκ hp Y F V T n i).1
        (summed (p (i+1)) (source hc hκ hp Y F V T n i).1)) (t : ℝ) :
    Polynomial.residual hh (positive (hp i) hκ) ht (Polynomial.field hκ hp V N t i)
      (Polynomial.field hκ hp V N t (i+1)) (column hc hκ hp Y F V T i N t).1 =
    ∑ n : Fin N, t^(n.val+1) • (V n.val (i+1) -
      (advance hh (positive (hp i) hκ) ht (V n.val i) +
        summed (p (i+1)) (source hc hκ hp Y F V T n.val i).1)) := by
  let a (n : Fin N) := t^(n.val+1)
  have h₁ := Converges.sum (fun n : Fin N => (h n.val n.isLt).1) a
  have h₂ := Converges.sum (fun n : Fin N => (h n.val n.isLt).2.1) a
  have h₃ := Converges.sum (fun n : Fin N => (h n.val n.isLt).2.2) a
  simp only [Polynomial.residual,Polynomial.field,column,curve,Prod.fst_sum,Prod.smul_fst]
  rw [h₁,h₂,h₃]
  simp only [a,map_sum,map_smul,smul_sub,smul_add,sum_sub_distrib,sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
