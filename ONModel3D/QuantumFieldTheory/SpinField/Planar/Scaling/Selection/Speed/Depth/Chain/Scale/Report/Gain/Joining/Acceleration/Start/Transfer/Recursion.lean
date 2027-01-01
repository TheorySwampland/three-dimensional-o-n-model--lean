module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Step

/-! The raw expansion keeps the exterior test on one side and evaluates the other side on the scalar table. The insertion follows the side containing its center. -/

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

def primary (F : Frame κ) (b : Pair F) (w : Flow.Family) (q : Flow.Sphere) :=
  F.closed b.1 true (tag (w,q))

def secondary (F : Frame κ) (b : Pair F) (w : Flow.Family) (q : Flow.Sphere) :=
  F.closed b.2 false (tag (w,q))

def openValue (F : Frame κ) (W : Values) (d : Vector F) (A : Dual F) :
    ℕ → Values → Flow.Family → Flow.Sphere → ℝ
  | 0, V, w, q => plain F W V d w q
  | n+1, V, w, q =>
    if tag (w,q) ∈ F.blocked then
      openValue F W d A n V (F.dropped (tag (w,q))).1 q -
        ∑ b : Pair F, A b *
          (if tag (w,q) ∈ F.interior then
            openValue F W d A n W (primary F b w q) q * V (secondary F b w q)
           else W (primary F b w q) * openValue F W d A n V (secondary F b w q) q)
    else plain F W V d w q

theorem open_zero (F : Frame κ) (W : Values) (d : Vector F) (A : Dual F)
    (n : ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    openValue F W d A n 0 w q = 0 := by
  induction n generalizing w with
  | zero => simp [openValue,plain,connected]
  | succ n ih =>
    rw [openValue]
    split
    · simp [ih]
    simp [plain,connected]

theorem open_clear {F : Frame κ} (W V : Values) (d : Vector F) (A : Dual F)
    (n : ℕ) {w : Flow.Family} {q : Flow.Sphere} (h : tag (w,q) ∉ F.blocked) :
    openValue F W d A n V w q = plain F W V d w q := by
  cases n with
  | zero => rfl
  | succ n => rw [openValue,ite_eq_right h]

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
