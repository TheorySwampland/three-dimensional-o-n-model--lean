module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening

/-! Compare the calibration box and the larger cylinder used by the
relay. All direct predictions and the cost of their truncations commute
with restriction of the actual formal law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (project)
open scoped Classical

variable {A I J X : Type} [Fintype A] [Fintype I] [Fintype J]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S Z : Finset Site}
    {h : S ⊆ Z} {k m s : ℕ} {n : ℤ}
    {U : ℤ → Expansion ℕ A X} {x : X}
    {T : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {T' : Kernel (↥Z → A) J} {V' : Kernel (↥Z → A) I}

def Pull (h : S ⊆ Z) (T : Kernel (↥S → A) J) (T' : Kernel (↥Z → A) J) :=
  ∀ w, T'.prob w = T.prob (project h w)

namespace Pull

theorem sample (h : S ⊆ Z) (K : Channel (width m) A) (a : Entry.Ring)
    (u : Entry.support K a ⊆ S) (v : Entry.support K a ⊆ Z) :
    Pull h (Entry.sample K a u) (Entry.sample K a v) := fun _ => rfl

theorem point (h : S ⊆ Z) (A : Type) [Fintype A] (y : Site) (hy : y ∈ S) (hz : y ∈ Z) :
    Pull h (Expense.pointKernel A ⟨y,hy⟩) (Expense.pointKernel A ⟨y,hz⟩) := fun _ => rfl

omit [Fintype A] in
theorem join (ht : Pull h T T') (hv : Pull h V V') : Pull h (T.join V) (T'.join V') := by
  intro w
  simp only [Kernel.join,ht w,hv w]

variable (hb : Baseline U s n) (hc : Consistent U s n) (x : X)

local notation "Q" => table hb S x
local notation "W" => table hb Z x

include hc

theorem charge (ht : Pull h T T') (o : J) : (W).charge T' o = (Q).charge T o := by
  rw [Model.charge,Model.charge,table_mass,table_mass,hc h (fun w => T.prob w o)]
  have hp (w) := congrFun (ht w) o
  simp only [hp,Function.comp_def]

theorem tilt (ht : Pull h T T') (o : J) : (W).tilt T' o = (Q).tilt T o := by
  rw [Model.tilt,Model.tilt,table_density,table_density,hc h (fun w => T.prob w o)]
  have hp (w) := congrFun (ht w) o
  simp only [hp,Function.comp_def]

theorem fare (ht : Pull h T T') (k : ℕ) (r : ℝ) (f : J → Direction) :
    (W).fare T' k r f = (Q).fare T k r f := by
  simp only [Model.fare,ht.charge hb hc x]

theorem prediction (ht : Pull h T T') (hv : Pull h V V')
    (k : ℕ) (r δ : ℝ) (f : I → Direction) :
    (W).predict T' V' k r δ f = (Q).predict T V k r δ f := by
  funext o
  simp only [Model.predict,Model.conditional,Model.adjustment,ht.charge hb hc x,ht.tilt hb hc x,
    (ht.join hv).charge hb hc x,(ht.join hv).tilt hb hc x]

theorem direct (ht : Pull h T T') (hv : Pull h V V')
    (k : ℕ) (r δ B : ℝ) (f : I → Direction) :
    reading W T' V' k r δ B f = reading Q T V k r δ B f := by
  rw [reading,reading,ht.prediction hb hc x hv]

theorem removed (ht : Pull h T T') (hv : Pull h V V')
    {q : Exchange.Projection.Bounds k} {δ : ℝ} {u : I → Direction}
    (he : Removed q Q T V δ u) : Removed q W T' V' δ u := by
  rw [Removed,ht.fare hb hc x,ht.prediction hb hc x hv,ht.direct hb hc x hv]
  exact he

end Pull

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
