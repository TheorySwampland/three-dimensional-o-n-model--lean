module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Gate

/-! A similar argument transports the matrix contraction of two words. The exterior and interior words are identified separately, including their two colour signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}

open Acceleration.Start.Transfer (Pair)

def pairNodes (F : Frame κ) (i : Pair F) :=
  (nodes (F.topWord i.1 Frame.unit.2),nodes (F.lowWord i.2))

def transformed (g : Group3) (k : Finset Item × Finset Item) :=
  (k.1.image (Cube.item g),k.2.image (Cube.item g))

def pairSign (F : Frame κ) (g : Group3) (i : Pair F) :=
  polarity g.2 (F.topWord i.1 Frame.unit.2) * polarity g.2 (F.lowWord i.2)

theorem pair_signs (g : Group3) (hf : Fit F) {i j : Pair F}
    (he : pairNodes F i = pairNodes F j) :
    pairSign F g i = pairSign F g j :=
  congrArg₂ (· * ·)
    (signs_eq g hf ((hf.outer i.1).legal _) ((hf.outer j.1).legal _) (congrArg Prod.fst he))
    (signs_eq g hf ((hf.inner i.2).legal _) ((hf.inner j.2).legal _) (congrArg Prod.snd he))

def Fixed (F : Frame κ) (D : Pair F → ℝ) (g : Group3) : Prop :=
  ∀ f : Finset Item → Finset Item → ℝ,
    (∑ i, D i * (pairSign F g i * f (transformed g (pairNodes F i)).1
      (transformed g (pairNodes F i)).2)) =
    ∑ i, D i * f (pairNodes F i).1 (pairNodes F i).2

theorem matrix (hf : Fit F) {D : Pair F → ℝ} {g : Group3} (hD : Fixed F D g)
    (s : ℝ) (p q : Pair F → ℝ)
    (hp : ∀ i j, pairNodes F i = pairNodes F j → p i = p j)
    (hq : ∀ i j, pairNodes F i = pairNodes F j → q i = q j)
    (he : ∀ i j, transformed g (pairNodes F i) = pairNodes F j →
      p i = s * pairSign F g i * q j) :
    (∑ i, D i * p i) = s * ∑ i, D i * q i := by
  refine weighted D D (pairSign F g) (fun i => transformed g (pairNodes F i))
    (pairNodes F) s p q ?_ (fun f => hD (fun a b => f (a,b))) ?_ hq he
  · intro i
    rw [pairSign,mul_mul_mul_comm,Cube.square,Cube.square,mul_one]
  intro i j hi
  have hu : pairNodes F i = pairNodes F j :=
    Prod.ext (unturn g (congrArg Prod.fst hi)) (unturn g (congrArg Prod.snd hi))
  rw [pair_signs g hf hu,hp i j hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
