module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Symmetry

/-! The normalization series of a raw magnetic insertion depends on the reference
distance alone. Both the cube action and any ordering of the legs therefore commute
with the full normalized source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Finset Reference WordJet PowerSeries
open Recovery.Letter.Restart.Symmetry (Group3 digit site)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Actual.Ancestor
open Lag.Puncture (original source)
open Survey (Index)
open Expense (Same)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {μ : Fin 2 → A → ℝ} {s j n k : ℕ}
    {a : Group3} {w w' : List Signal.Mark}

theorem Whole.ray (h : Whole β U s j n k) (a : Group3)
    (x : X) (y : ↥(box n) → A) :
    Same k (Profile.ray (U (-(j:ℤ)) (box n) (carryWord β a n y) s) x)
      (Profile.ray (U (-(j:ℤ)) (box n) y s) x) := by
  intro d hd
  have hv : (Pi.single (carryWord β a n y) (1:ℝ)) ∘ carryWord β a n = Pi.single y 1 := by
    funext z
    rw [Function.comp_apply]
    by_cases hz : z = y
    · rw [hz,Pi.single_eq_same,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne ((carryWord β a n).injective.ne hz),Pi.single_eq_of_ne hz]
  have he := h a d hd x (Pi.single (carryWord β a n y) 1)
  rw [hv,Coordinate.reading_single,Coordinate.reading_single,coeff_mk,coeff_mk] at he
  simpa only [Profile.ray,coeff_mk] using he.symm

theorem Matching.source (p : Matching a w w') (hμ : Colored β μ) (x : X)
    (hw : ∀ i : Index w, (w.get i).1 ∈ box n)
    (hw' : ∀ i : Index w', (w'.get i).1 ∈ box n) (y : ↥(box n) → A) :
    Lag.Puncture.source μ U s j x w' hw' (carryWord β a n y) =
      C (sign a w) * Lag.Puncture.source μ U s j x w hw y := by
  rw [Lag.Puncture.source,Lag.Puncture.source,sign,map_prod,← prod_mul_distrib]
  symm
  refine Fintype.prod_equiv p.order _ _ fun i => ?_
  let z : ↥(box n) := ⟨(w.get i).1,hw i⟩
  have he : (⟨(w'.get (p.order i)).1,hw' (p.order i)⟩ : ↥(box n)) = digit a.1 n z :=
    Subtype.ext (congrArg Prod.fst (p.place i))
  have hh : carryWord β a n y (digit a.1 n z) = β a (y z) := by
    change β a (y ((digit a.1 n).symm (digit a.1 n z))) = _
    rw [Equiv.symm_apply_apply]
  rw [he,hh,p.place]
  simp only [turnMark,original,Exchange.Lift.read,hμ a _ (y z),map_mul,mul_assoc]
  rfl

theorem Whole.source (h : Whole β U s j n k) (hμ : Colored β μ)
    (he : (w.map (turnMark a)).Perm w') (x : X)
    (hw : ∀ i : Index w, (w.get i).1 ∈ box n)
    (hw' : ∀ i : Index w', (w'.get i).1 ∈ box n) :
    Same k (Lag.read U s j x (source μ U s j x w' hw'))
      (C (sign a w) * Lag.read U s j x (source μ U s j x w hw)) := by
  obtain ⟨p⟩ := match_map he
  intro d hd
  rw [Lag.read,Lag.read,mul_sum,map_sum,map_sum]
  symm
  refine Fintype.sum_equiv (carryWord β a n) _ _ fun y => ?_
  rw [p.source hμ,mul_left_comm (C (sign a w))]
  exact ((h.ray a x y).mul (w := C (sign a w) * Lag.Puncture.source μ U s j x w hw y)
    (z := C (sign a w) * Lag.Puncture.source μ U s j x w hw y) (fun _ _ => rfl) d hd).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
