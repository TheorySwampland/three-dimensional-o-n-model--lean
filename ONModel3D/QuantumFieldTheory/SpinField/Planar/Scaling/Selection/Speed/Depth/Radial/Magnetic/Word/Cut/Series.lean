module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Gram

/-! Fill all cuts from a single family of calibrated word readings.
Each Gram matrix is formed before inversion, in the same direction as
the other factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Finset Network.Diagram WordJet PowerSeries
open Arm (Graded)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α β κ : Type} [Fintype κ] [DecidableEq κ] {s : Shape} {K : Type*} [CommRing K]

namespace Program

def plain (P : Program α β) : Prop := ∀ i, P.done i = 0

def mean (c : ℝ →+* K) (p : Multiset α → K) (P : Program α β) :=
  ∑ i, c (P.weight i) * p (P.free i)

theorem finish_eq {P : Program α β} (h : P.plain) (c : ℝ →+* K) (g : Slot α β → K) :
    P.finish c g = P.mean c (fun w => g (.inl w)) := by
  simp only [finish,mean,h _,Multiset.map_zero,Multiset.prod_zero,mul_one]

theorem plain.mul {P Q : Program α β} (h : P.plain) (h' : Q.plain) : (P.mul Q).plain := by
  intro i
  exact (congrArg₂ (· + ·) (h i.1) (h' i.2)).trans (zero_add _)

theorem mean_graded {p : Multiset α → X → Direction} (h : ∀ w, Graded (p w)) (P : Program α β) :
    Graded (fun x => P.mean PowerSeries.C (fun w => p w x)) :=
  Graded.sum fun i _ => (Graded.constant (P.weight i)).mul (h (P.free i))

theorem finish_graded {g : Slot α β → X → Direction} (h : ∀ u, Graded (g u)) (P : Program α β) :
    Graded (fun x => P.finish PowerSeries.C (fun u => g u x)) := by
  unfold finish
  refine Graded.sum fun i _ => ((Graded.constant _).mul (h _)).mul ?_
  have hm (w : Multiset (Slot α β)) : Graded (fun x => (w.map (fun u => g u x)).prod) := by
    induction w using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero,Multiset.prod_zero]
      exact Graded.one
    | cons a w ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      exact (h a).mul ih
  exact hm _

end Program

def Wall.matrix (c : ℝ →+* K) (p : Multiset α → K) (W : Wall α β κ) : Matrix κ κ K :=
  Matrix.of fun i j => ((W.outside i).mul (W.inside j)).mean c p

namespace Scheme

variable (S : Scheme s α (Key s κ) κ) (p : Multiset α → X → Direction)

def slot : Slot α (Key s κ) → X → Direction
  | .inl w => p w
  | .inr (i,j,k,l) => fun x =>
      Arm.inverse ((S.wall i j).matrix PowerSeries.C (fun w => p w x)) k l

def series (A B : ℝ) (y : Data s) (x : X) : Direction :=
  (S.program A B y).finish PowerSeries.C (fun t => S.slot p t x)

theorem slot_graded (h : ∀ w, Graded (p w)) (t : Slot α (Key s κ)) :
    Graded (S.slot p t) := by
  rcases t with w | ⟨i,j,k,l⟩
  · exact h w
  exact Graded.inverse (A := fun x => (S.wall i j).matrix PowerSeries.C (fun w => p w x))
    (fun a b => Program.mean_graded h ((S.wall i j).outside a |>.mul ((S.wall i j).inside b))) k l

theorem graded (h : ∀ w, Graded (p w)) (A B : ℝ) (y : Data s) : Graded (S.series p A B y) :=
  Program.finish_graded (S.slot_graded p h) _

theorem inverse_spec (h : ∀ w, Graded (p w)) (i : Chain s) (j : ℕ) (U : Matrix κ κ ℝ)
    (hU : U * ((S.wall i j).matrix PowerSeries.C (fun w => p w 0)).map (coeff 0) = 1)
    (x : X) :
    (S.wall i j).matrix PowerSeries.C (fun w => p w x) *
      Matrix.of (fun k l => S.slot p (.inr (i,j,k,l)) x) = 1 :=
  Arm.inverse_all (A := fun z => (S.wall i j).matrix PowerSeries.C (fun w => p w z))
    (fun a b => Program.mean_graded h ((S.wall i j).outside a |>.mul ((S.wall i j).inside b))) U hU x

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem homogeneous (A B : ℝ) (y : Data s) (x : X) (w : ℝ)
    (u : Slot α (Key s κ) → Meet.Graph.Slot) (hu : ∀ t, (u t).series = S.slot p t x) (k : ℕ) :
    let U := (S.program A B y).assembly u w
    U.collect (U.coefficient k) = w * coeff k (S.series p A B y x) := by
  intro U
  unfold U
  rw [Program.homogeneous]
  simp only [hu,series]

end Scheme

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
