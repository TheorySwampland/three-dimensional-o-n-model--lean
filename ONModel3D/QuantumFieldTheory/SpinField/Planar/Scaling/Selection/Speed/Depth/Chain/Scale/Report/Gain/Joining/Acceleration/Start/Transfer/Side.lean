module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Evaluation

/-! A blocked operator reduces to a single choice of side, with no separate restriction on the output test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Passage (SiteOpen)

variable {D : Bool → Kernel} {d : Vector F} {A : Dual F} {W V : Values}
    {p : Place} {j : Bool} {a₀ : Wide} {z f : Table.Map Flow.Family}

theorem split_eval (F : Frame κ) (j : Bool) (K : ℝ) (a₀ : Wide) (k : Bool)
    (D : Bool → Kernel) (z : Table.Map Flow.Family) (A : Dual F)
    (f : Table.Map Flow.Family) (p : Place) :
    Transfer.split F j K a₀ k D z A f p = bypass F j K (D j f) p -
      ∑ b, A b * branch F j K a₀ b D z k f p := by
  change Table.eval p (Transfer.split F j K a₀ k D z A f) = _
  simp only [Transfer.split,_root_.sub_apply,_root_.sum_apply,_root_.smul_apply,map_sub,
    map_sum,map_smul,smul_eq_mul]
  rfl

theorem opened_step (T : Tuning κ) (hc : 1 ≤ c) (h : p ∈ blocked F) (n : ℕ)
    (d : Vector F) (A : Dual F) (a₀ : Wide) (z : Table.Map Flow.Family)
    (f : Table.Map Flow.Family) (j : Bool) :
    let D := opened F T K a₀ hc z d A n
    opened F T K a₀ hc z d A (n+1) j f p =
      c * (bypass F j K (D j f) p -
        ∑ b, A b * (if p ∈ inside F then branch F j K a₀ b D z true f p
          else branch F j K a₀ b D z false f p)) := by
  intro D
  rw [opened]
  refine (select_eval (blocked_meas F) _ _ f p).trans ?_
  rw [ite_eq_left h]
  change c * select (inside F) (inside_meas F)
    (Transfer.split F j K a₀ true D z A) (Transfer.split F j K a₀ false D z A) f p = _
  refine congrArg (c * ·) ((select_eval (inside_meas F) _ _ f p).trans ?_)
  by_cases hi : p ∈ inside F
  · simp only [ite_eq_left hi,split_eval]
  simp only [ite_eq_right hi,split_eval]

theorem Correct.cuts (ih : Correct F K u r a₀ c W d A n D)
    (h : SiteOpen F K u r X (n+1) p.2.1 p.2.2) (hb : p ∈ blocked F)
    (hs : Start.Contact.Setup F T u) (ha : a₀.val ≤ p.1.val)
    (hv : Reads F u r X j p.1 f c V) (hz : Scalar F a₀ z c W) (b : Pair F) :
    carry F j p * (c * (if p ∈ inside F then branch F j K a₀ b D z true f p
        else branch F j K a₀ b D z false f p)) =
      amount c p.2.1 * (if tag p.2 ∈ F.interior then
        openValue F W d A n W (primary F b p.2.1 p.2.2) p.2.2 * V (secondary F b p.2.1 p.2.2)
        else W (primary F b p.2.1 p.2.2) *
          openValue F W d A n V (secondary F b p.2.1 p.2.2) p.2.2) := by
  by_cases hi : p ∈ inside F
  · rw [ite_eq_left hi,ite_eq_left (show tag p.2 ∈ F.interior from hi)]
    exact ih.left h hb hs ha hv hz b hi
  rw [ite_eq_right hi,ite_eq_right (show tag p.2 ∉ F.interior from hi)]
  exact ih.right h hb hs ha hv hz b hi

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
