module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Phase

/-! Retain the original bordered matrix in the sheet variable. Its invertibility at the reference follows from the very same two hypotheses used for the static response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring Classical

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {α u : Wide} {δ θ : ℝ}

local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ

variable {m : ℕ} [NeZero m] (A : F.Quantity o (κ × κ)) (B : F.Quantity o (κ × Fin m))
    (ha : A.weight = Weight.one) (hb : B.weight = Weight.one)
    (normal : Fin m → κ → ℝ)

def block (α : Wide) (T : F.Tables) :=
  Flow.border normal ((A.elim B ha hb).sampled α T)

theorem block_analytic (α : Wide) :
    AnalyticAt ℝ (block A B ha hb normal α) o :=
  analyticAt_const.add (((Flow.borderLinear κ m).analyticAt _).comp
    ((A.elim B ha hb).analytic_sampled α))

theorem block_reference (h : Flow.Steady F.cost F.period_pos o V) (α : Wide) :
    block A B ha hb normal α o =
      Flow.border normal (Flow.bounded (Sum.elim (A.form V) (B.form V))) := by
  rw [block,Symbol.sampled_base _ rfl h,Symbol.elim_form]

def point (s : F.Solvable ι N r o V) (α : Wide) :=
  block (F.propagator s.ladder rfl s.climb rfl)
    (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl N.normal α

def vacuum (s : F.Solvable ι N r o V) (α : Wide) :=
  block (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl (fun _ => N.vacuum) α

theorem point_unit (s : F.Solvable ι N r o V) (α : Wide) : IsUnit (point s α o) := by
  have he := block_reference (F.propagator s.ladder rfl s.climb rfl)
    (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl N.normal s.steady α
  unfold point
  rw [he]
  exact s.point

theorem vacuum_unit (s : F.Solvable ι N r o V) (α : Wide) : IsUnit (vacuum s α o) := by
  have he := block_reference (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl (fun _ => N.vacuum) s.steady α
  unfold vacuum
  rw [he]
  exact s.empty

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
