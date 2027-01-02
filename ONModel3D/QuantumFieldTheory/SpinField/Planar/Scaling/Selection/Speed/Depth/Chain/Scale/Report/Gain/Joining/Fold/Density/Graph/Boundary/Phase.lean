module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Closing.Moving

/-! The period defect read from the selected stronger width is analytic on the sheet and vanishes at the actual reference point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

open Filter Network
open Network.Flow (Wide Frame Tuning Weight Symbol)
open scoped Topology _root_.Ring Classical

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {s : F.Solvable ι N r o V} {α u : Wide} {δ θ : ℝ}

local notation "G₀" => Fin r → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ

def extract (F : Frame κ) (α : Wide) : F.Tables →L[ℝ] Table.Map F.Tone :=
  Flow.pullback (fun t => (α.width,t.val)) (measurable_const.prodMk measurable_subtypeVal)
    (fun _ => 1) measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem extract_val (F : Frame κ) (α : Wide) (T : F.Tables) :
    extract F α T = F.slice T α.width := Table.ext fun _ => one_mul _

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem extract_put (F : Frame κ) (o : F.Tables) (α : Wide) (x : Table.Map F.Tone) :
    extract F α (F.put o α.width x) = x := by
  rw [extract_val]
  exact Table.ext (F.put_apply o α.width x)

def phase (s : F.Solvable ι N r o V) (α u : Wide) (T : F.Tables) : M₀ :=
  (s.equationAt u).period (F.widen α.val u.val (extract F α T))

theorem phase_analytic (s : F.Solvable ι N r o V) (h : α.val ≤ u.val) :
    AnalyticAt ℝ (phase s α u) o := by
  have he := (congrArg (F.widen α.val u.val) (extract_val F α o)).trans
    (F.slice_widen s.steady α u h)
  exact (s.equationAt u).period_analytic.comp_of_eq
    (((F.widen α.val u.val).analyticAt _).comp ((extract F α).analyticAt _)) he

theorem phase_zero (data : s.PeriodData) (h : α.val ≤ u.val) :
    phase s α u o = 0 := by
  rw [phase,extract_val,F.slice_widen s.steady α u h,data.period_zero]

theorem phase_put (s : F.Solvable ι N r o V) (α u : Wide) (x : Table.Map F.Tone) :
    phase s α u (F.put o α.width x) = (s.equationAt u).period (F.widen α.val u.val x) := by
  rw [phase,extract_put]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
