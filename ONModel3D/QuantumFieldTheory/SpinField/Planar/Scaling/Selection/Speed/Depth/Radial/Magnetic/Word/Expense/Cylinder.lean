module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Load

/-! Identify both raw readings and the marginal law after projection to the actual word support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1400000

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness shell Index Sensed axis)
open Layout (budget diameter)
open Meet.Mixing (mean)
open Meet.Reading (project)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k n : ℕ} {K : Channel (width m) A} {w : List Signal.Mark}
    {U : ℤ → Expansion ℕ A X}
    {mark : Fin 2 → A → ℝ} {q : Letters A}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "S" => box (extentBox m j)
local notation "G" => Profile.test U s (-(j:ℤ))
namespace Record
variable (h : Record K g j w) (i : Index w)
    (h₀ : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (x : X)
local notation "a" => w.get i
local notation "D" => (Prod.fst (Prod.snd (w.get i)) : ℕ)
local notation "r" => axis D
local notation "Q" => table h₀ S x
local notation "P₀" => pointKernel (U := box (extentBox m j)) A (Subtype.mk 0 (Position.point (Record.zero h i)))
local notation "P₁" => pointKernel (U := box (extentBox m j)) A (Subtype.mk r (Position.point (Record.axial h i)))
local notation "P₂" => pointKernel (U := box (extentBox m j)) A (Subtype.mk (Prod.fst a) (Position.point (Record.fits h i)))

include hc

omit [MeasurableSpace A] in
theorem reference (mark : Fin 2 → A → ℝ) :
    G (Survey.reference K Y mark w i) x =
      (Q).law (report P₀ (fun z => C (mark 0 z)) * report P₁ (fun z => C (mark 0 z))) := by
  rw [hc h.parcel.inside,← table_raw h₀]
  unfold Model.raw
  refine congrArg (Q).law (funext fun y => ?_)
  rw [Pi.mul_apply,point_report,point_report,← map_mul]
  rfl

omit [MeasurableSpace A] in
theorem raw (mark : Fin 2 → A → ℝ) (o : Survey.Output Y w A i) :
    G (fun y => Survey.singleDraw K Y w i o y * Survey.marker K Y mark w i y) x =
      fiber Q P₂ (h.thin i) (fun z => C (mark a.2.2 z)) o := by
  rw [hc h.parcel.inside,← table_raw h₀,← isolate]
  unfold Model.raw
  refine congrArg (Q).law (funext fun y => ?_)
  rw [Pi.mul_apply,point_report,mul_comm (C _),Function.comp_apply,map_mul]
  simp only [report,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

omit [MeasurableSpace A] in
theorem baseline_draw (o : Survey.Output Y w A i) :
    Profile.base (G (Survey.singleDraw K Y w i o)) = (Q).charge (h.thin i) o := by
  rw [hc h.parcel.inside,Model.charge,table_mass]
  rfl

omit [MeasurableSpace A] in
theorem unit (o : Survey.Output Y w A i) :
    Profile.unitSeries (G (Survey.singleDraw K Y w i o)) x = (Q).tilt (h.thin i) o := by
  rw [hc h.parcel.inside,Model.tilt,table_density]
  rfl

theorem mass (hq : Profile.base ∘ Profile.test U s (-(j:ℤ)) («S» := V) = mean q V)
    (o : Survey.Output Y w A i) :
    Density.mass (Survey.singleDraw K Y w i) q o = (Q).charge (h.thin i) o :=
  (congrFun hq (Survey.singleDraw K Y w i o)).symm.trans (h.baseline_draw i h₀ hc x o)

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
