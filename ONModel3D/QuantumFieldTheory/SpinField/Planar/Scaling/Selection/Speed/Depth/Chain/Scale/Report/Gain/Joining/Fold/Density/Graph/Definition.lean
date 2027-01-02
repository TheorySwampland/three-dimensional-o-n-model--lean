module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Deposit
import Mathlib.Tactic.Ring

/-! Differentiate the actual signed cut program in the space of ordinary records. Each inverse matrix contributes the negative sandwiched variation of its own wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ α β : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k s : ℕ} {H K M ε δ c K' : ℝ}
    {r : Realization b t} {f g : Words t → Direction}

def terms (P : Cut.Program α β) (u : Cut.Slot α β → Direction)
    (v : Cut.Slot α β → Direction) :=
  ∑ i, C (P.weight i) * ∑ j, v (P.item i j) *
      ∏ l ∈ univ.erase j, u (P.item i l)

def variation (P : Cut.Program α β) (u : Cut.Slot α β → Direction) :
    (Cut.Slot α β → Direction) →ₗ[Direction] Direction where
  toFun := terms P u
  map_add' h k := by
    simp only [terms,Pi.add_apply,add_mul,sum_add_distrib,mul_add]
  map_smul' r h := by
    simp only [RingHom.id_apply,terms,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

def gate (W : Cut.Wall α β κ) (f h : Multiset α → Direction) :=
  let G := Arm.inverse (W.matrix C f)
  Neg.neg (G * W.matrix C h * G)

omit [Fintype κ] [DecidableEq κ] in
theorem matrix_add (W : Cut.Wall α β κ) (f h : Multiset α → Direction) :
    W.matrix C (f+h) = W.matrix C f + W.matrix C h := by
  refine Matrix.ext fun i j => ?_
  simp only [Cut.Wall.matrix,Matrix.of_apply,Cut.Program.mean,Pi.add_apply,mul_add,
    sum_add_distrib,Matrix.add_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem matrix_smul (W : Cut.Wall α β κ) (r : Direction) (h : Multiset α → Direction) :
    W.matrix C (r • h) = r • W.matrix C h := by
  refine Matrix.ext fun i j => ?_
  simp only [Cut.Wall.matrix,Matrix.of_apply,Cut.Program.mean,Pi.smul_apply,Matrix.smul_apply,
    smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

def slots (b : Book κ) (t : F.Tone) (f h : Words t → Direction) :
    Contact.Slot t → Direction
  | .inl w => h w
  | .inr (i,l,x,y) => gate (wall b t i l) f h x y

def response (b : Book κ) (t : F.Tone) (f : Words t → Direction) :
    (Words t → Direction) →ₗ[Direction] (Contact.Slot t → Direction) where
  toFun := slots b t f
  map_add' h k := by
    funext z
    rcases z with w|⟨i,l,x,y⟩
    · rfl
    simp only [slots,gate,Pi.add_apply,matrix_add,mul_add,add_mul,neg_add,Matrix.add_apply]
  map_smul' r h := by
    funext z
    rcases z with w|⟨i,l,x,y⟩
    · rfl
    simp only [RingHom.id_apply,slots,gate,Pi.smul_apply,matrix_smul,mul_smul_comm,
      smul_mul_assoc,← smul_neg,Matrix.smul_apply]

def differential (b : Book κ) (t : F.Tone) (f : Words t → Direction) :
    (Words t → Direction) →ₗ[Direction] Direction :=
  (variation (code b t) (fill b t f)).comp (response b t f)

theorem differential_apply (b : Book κ) (t : F.Tone) (f h : Words t → Direction) :
    differential b t f h = terms (code b t) (fill b t f) (slots b t f h) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
