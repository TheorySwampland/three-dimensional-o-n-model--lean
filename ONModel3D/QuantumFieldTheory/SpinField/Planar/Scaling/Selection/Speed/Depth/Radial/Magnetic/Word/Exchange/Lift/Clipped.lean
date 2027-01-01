module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Express the clipped reading as a self-test against the raw normalized letter. The test radius may now be reduced without changing which outputs were clipped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

open Survey (Index shell thickness)
open Expense (pointKernel)
open Entry (support sample Output)
open Wedge (Matches)
variable [Nonempty A] {g : ℕ} {K₀ : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {D δ c B r' H E : ℝ}

omit [Nonempty A] [Fintype A] in
theorem clipped (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (hr : 0 ≤ r') (hu : r' ≤ r) (v : Direction) :
    testNorm k r' (Leaf.clip k r H δ v) ≤ 2*H := by
  let y := Leaf.clip k r H δ v
  have hh := map_add_le_add (testNorm k r) (y - C (coeff 0 y)) (C (coeff 0 y))
  rw [sub_add_cancel] at hh
  have hx : testNorm k r (C (coeff 0 y)) ≤ H := by
    rw [testNorm,radius_C,realNorm_eq]
    exact Leaf.zero (zero_le_one.trans hH)
  exact (Exchange.reduce hr hu k y).trans (hh.trans ((add_le_add
    (show testNorm k r (y-C (coeff 0 y)) ≤ δ from Leaf.higher hδ) hx).trans
      (by linarith only [hH,hd])))

omit [Nonempty A] in
theorem absent (hc : Meet.Mixing.Interior K₀) (g j : ℕ) (a : Signal.Mark) :
    a.1 ∉ support K₀ (Entry.thin m g j a) := by
  intro h
  apply Survey.inner_clear hc (a := a) h
  exact Survey.core_field
    ((Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box _ _ _).mpr
      (by rw [sub_self,norm_zero]; positivity))

theorem read_self (hb : Baseline U s n) (hc : Consistent U s n)
    (h : Leaf.Directional (Survey.panel K₀ Y mark w)
      (Profile.test U s n) x k r H δ c B j)
    (hs : ∀ i : Index w, support K₀ (Y (w.get i)) ⊆ S)
    (i : Index w) (hz : (w.get i).1 ∈ S) :
    let a := w.get i
    let v := Leaf.normalizer K₀ Y mark U s n x a
    let Q := table hb S x
    let T := sample K₀ (Y a) (hs i)
    Matches Q T k r (Leaf.forecast K₀ Y mark U s n x a k r H δ)
      (source Q (pointKernel A ⟨a.1,hz⟩) (read mark v a.2.2) T) (exp (-c*j)*Leaf.defect k B) := by
  intro a v Q T f hf
  have he : report (pointKernel A ⟨a.1,hz⟩) (read mark v a.2.2) =
      fun y => C (Leaf.marker mark a hz y)*v := by
    funext y
    rw [Expense.point_report]
    rfl
  rw [source,he]
  exact Leaf.replacement K₀ Y mark x w hb hs hc h i hz f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
