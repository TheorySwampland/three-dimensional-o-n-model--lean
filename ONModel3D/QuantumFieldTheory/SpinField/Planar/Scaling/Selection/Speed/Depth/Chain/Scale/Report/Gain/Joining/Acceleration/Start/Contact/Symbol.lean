module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Motor

/-! The scalar factors of the two local corrections are unweighted analytic symbols. The length of the retained chain remains a free slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {o : F.Tables} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  {d : ℕ} (M : Motor F T d o)

abbrev Index (d : ℕ) := ℕ × Fin 2 × Fin d

def dual : F.Quantity o (Fin F.ends.count × (Fin 2 × Fin d)) :=
  F.charge (F.act M.dual M.dual_weight (M.near.pull
    (fun q : κ × Fin 2 × Fin d => (.inl q.1,q.2)) .of_discrete)
      (Symbol.pull_one M.near_weight _ _)) rfl

def start : End F → F.Quantity o (Index d)
  | .inl c => (M.zeroth.pull Prod.fst measurable_fst).times
      (M.near.pull (fun q : Index d => (.inr c,q.2)) .of_discrete)
      (Symbol.pull_one M.zeroth_weight _ _) (Symbol.pull_one M.near_weight _ _)
  | .inr i => (M.first.pull Prod.fst measurable_fst).times
      ((dual M).pull (fun q : Index d => (i,q.2)) .of_discrete)
      (Symbol.pull_one M.first_weight _ _) (Symbol.pull_one (show (dual M).weight = Weight.one
        from rfl) _ _)

theorem start_one (b : End F) : (start M b).weight = Weight.one := by
  cases b <;> rfl

def coefficient (b : End F) : F.Quantity o (Index d) :=
  (start M b).times (M.soft.pull (fun _ => ()) measurable_const)
    (start_one M b) (Symbol.pull_one M.soft_weight _ _)

theorem coefficient_one (b : End F) : (coefficient M b).weight = Weight.one := rfl

theorem point_form (c : Fin 2) (W : Flow.Family → ℝ) (n : ℕ) (i : Fin 2) (j : Fin d) :
    (coefficient M (.inl c)).form W (n,i,j) =
      M.zeroth.form W n * M.near.form W (.inr c,i,j) * M.soft.form W () := rfl

theorem template_form (a : Fin F.ends.count) (W : Flow.Family → ℝ)
    (n : ℕ) (i : Fin 2) (j : Fin d) :
    (coefficient M (.inr a)).form W (n,i,j) =
      M.first.form W n * (∑ k : κ, (∑ l : κ,
        M.dual.form W (k,l) * M.near.form W (.inl l,i,j)) * F.ends.right k a) *
          M.soft.form W () := rfl

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
