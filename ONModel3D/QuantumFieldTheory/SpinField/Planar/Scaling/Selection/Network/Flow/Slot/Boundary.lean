module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template

/-! Read every outer template on an arbitrary local measure, keeping the coefficient of each word explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open scoped Classical
open Flow.Frame (unit)

variable {κ : Type} [Fintype κ] {F : Frame κ} {u : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (η : Wide) (o : F.Tables)

/-- The outer reading of a single row of templates. -/
def row (i : κ) (x : Table.Map F.Tone) : Mass F u →L[ℝ] ℝ :=
  ∑ j, F.ends.left i j • pairing hA hu η (F.topWord j unit.2) o x

omit [Fintype κ] in
theorem row_analytic (i : κ) (x : Table.Map F.Tone) :
    AnalyticAt ℝ (row hA hu η o i) x :=
  Finset.analyticAt_fun_sum _ fun j _ =>
    (show AnalyticAt ℝ (fun _ => F.ends.left i j) x from analyticAt_const).smul
      (pairing_analytic hA hu η (F.topWord j unit.2) o x)

/-- The full reading of the outer templates on the fixed cube. -/
def outer (x : Table.Map F.Tone) : Mass F u →L[ℝ] κ → ℝ :=
  ∑ i, ((1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single i (1:ℝ))).comp (row hA hu η o i x)

theorem outer_analytic (x : Table.Map F.Tone) :
    AnalyticAt ℝ (outer hA hu η o) x := by
  unfold outer
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single i 1 : κ → ℝ)
  exact ((ContinuousLinearMap.compL ℝ (Mass F u) ℝ (κ → ℝ) L).analyticAt _).comp
    (row_analytic hA hu η o i x)

theorem outer_apply (x : Table.Map F.Tone) (v : Mass F u) (i : κ) :
    outer hA hu η o x v i = row hA hu η o i x v := by
  rw [outer,_root_.sum_apply,Finset.sum_apply]
  change (∑ j : κ, row hA hu η o j x v * (Pi.single j 1 : κ → ℝ) i) = _
  simp [Pi.single_apply]

theorem outer_point (x : Table.Map F.Tone) (v : Local F u) (i : κ) :
    outer hA hu η o x (point η v) i =
    ∑ j, F.ends.left i j * value F.cost F.period_pos (F.put o η.width x) η.width
      (join (F.topWord j unit.2) v.val) := by
  rw [outer_apply,row,_root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [_root_.smul_apply,pairing_point,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
