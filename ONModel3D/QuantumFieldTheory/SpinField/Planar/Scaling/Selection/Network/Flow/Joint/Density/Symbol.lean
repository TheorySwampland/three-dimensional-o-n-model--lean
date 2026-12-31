module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound

/-! Read an individual entry of a weighted analytic symbol
along an arbitrary local analytic representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Filter Module
open scoped Topology

variable {κ ι P : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P]
    {F : Frame κ} (o : F.Tables) (u : Wide) (x : (ι → ℝ) → Table.Map F.Tone)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

def sheet (z : ι → ℝ) := F.put o u.width (x z)

def chart (z : ι → ℝ) := value F.cost F.period_pos (sheet o u x z) u.width

def scalar (S : F.Quantity o P) (p : P) (z : ι → ℝ) := S.form (chart o u x z) p

def read (S : F.Quantity o P) (p : P) := sample Z M (scalar o u x S p)

variable {x} (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

omit [DecidableEq ι] in
include hx in
theorem sheet_analytic : AnalyticAt ℝ (sheet o u x) 0 := (Slot.put_analytic o u _).comp hx

omit [Fintype ι] [DecidableEq ι] in
include h₀ in
theorem sheet_base : sheet o u x 0 = o := by rw [sheet,h₀,F.put_slice]

variable (S : F.Quantity o P) (p : P)

omit [DecidableEq ι] in
include hx h₀ in
theorem formula :
    (fun z => S.map (sheet o u x z) (u,p) * S.weight.level u p) =ᶠ[𝓝 0] scalar o u x S p := by
  have ht := (sheet_analytic o u hx).continuousAt.tendsto
  rw [sheet_base o u h₀] at ht
  filter_upwards [ht.eventually S.eval] with z hz
  exact hz u p

omit [DecidableEq ι] in
include hx h₀ in
theorem analytic : AnalyticAt ℝ (scalar o u x S p) 0 := by
  have ha := S.analytic.comp_of_eq (sheet_analytic o u hx) (sheet_base o u h₀)
  exact ((((Table.eval (u,p)).analyticAt _).comp ha).mul
    (analyticAt_const (v := S.weight.level u p))).congr (formula o u hx h₀ S p)

include hx h₀ in
theorem sample_form :
    read o u x Z M S p =
      sample Z M (fun z => S.map (sheet o u x z) (u,p) * S.weight.level u p) :=
  Slot.Grid.congr Z M (formula o u hx h₀ S p).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
