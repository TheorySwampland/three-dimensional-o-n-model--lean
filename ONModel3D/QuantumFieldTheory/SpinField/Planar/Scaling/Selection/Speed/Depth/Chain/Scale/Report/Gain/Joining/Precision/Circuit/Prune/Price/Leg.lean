module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Residue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each leg keeps its real sphere. The larger protecting ball enforces the geometric separation needed to test several legs at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory Real Reference Network
open Critical.Interaction (radius)
open Chain.Scale.Report.Gain.Joining
open Shield.Raw.Gate (discount)
open Precision.Forest (Pack)
open Recovery.Letter
open Meet.Marker (word)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {μ : FieldLaw 2} {δ t D K d : ℝ} {I : Type} {p : I → Spot}
    {U : Set Volume.Space} {Y : Field 2 → ℝ} {R : Spot → Prop}

def Spot.tube (w : Spot) : Set Volume.Space := Metric.ball (Volume.center w.y) (16*w.R)

theorem Spot.tube_apart {w z : Spot} (hd : Disjoint w.tube z.tube) :
    16 * (w.R + z.R) ≤ radius (w.y-z.y) := by
  have hh := (disjoint_ball_ball_iff
    (mul_pos (by norm_num : (0:ℝ)<16) w.start) (mul_pos (by norm_num : (0:ℝ)<16) z.start)).mp
    (show Disjoint (Metric.ball (Volume.center w.y) (16*w.R))
      (Metric.ball (Volume.center z.y) (16*z.R)) from hd)
  rw [Volume.dist_center] at hh
  rw [mul_add]
  exact hh

def Spot.leg (w : Spot) (μ : FieldLaw 2) (V : Reader (A × Tag.Bits))
    (δ t K : ℝ) (ω : Field 2) :=
  |w.read μ V δ t 0 ω| * exp (-K/2)

def Leg (R : Spot → Prop) (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t K : ℝ)
    (U : Set Volume.Space) (Y : Field 2 → ℝ) :=
  ∃ w : Spot, R w ∧ w.tube ⊆ U ∧ Y = w.leg μ V δ t K

theorem pack_legs (h : Pack (Leg R μ V δ t K) U Y) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Spot), Wide p ∧
      (∀ i, R (p i)) ∧ (∀ i, (p i).tube ⊆ U) ∧
      Y = word univ (fun i => (p i).leg μ V δ t K) := by
  induction h with
  | unit u =>
    refine ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim,?_⟩
    funext ω
    simp [word]
  | single h =>
    obtain ⟨w,hr,hu,rfl⟩ := h
    refine ⟨Unit,inferInstance,fun _ => w,?_,fun _ => hr,fun _ => hu,?_⟩
    · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
    funext ω
    simp [word]
  | enlarge hu _ ih =>
    obtain ⟨I,hI,p,hp,hr,hv,rfl⟩ := ih
    exact ⟨I,hI,p,hp,hr,fun i => (hv i).trans hu,rfl⟩
  | join hd _ _ ih ik =>
    obtain ⟨I,hI,p,hp,hr,hv,rfl⟩ := ih
    obtain ⟨J,hJ,q,hq,hs,hw,rfl⟩ := ik
    refine ⟨I ⊕ J,inferInstance,Sum.elim p q,?_,?_,?_,?_⟩
    · rintro (i|i) (j|j) hn
      · exact hp i j (fun h => hn (congrArg Sum.inl h))
      · exact Spot.tube_apart (hd.mono (hv i) (hw j))
      · exact Spot.tube_apart (hd.symm.mono (hw i) (hv j))
      exact hq i j (fun h => hn (congrArg Sum.inr h))
    · rintro (i|i)
      · exact hr i
      exact hs i
    · rintro (i|i)
      · exact (hv i).trans Set.subset_union_left
      exact (hw i).trans Set.subset_union_right
    funext ω
    rw [Pi.mul_apply,word,word,word,Fintype.prod_sum_type]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
