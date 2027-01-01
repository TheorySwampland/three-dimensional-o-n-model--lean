module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Point
import Mathlib.Tactic.Ring

/-! Spatial displacement acts on a parent by the block width, and on a child by an ordinary lattice translation. The rule itself has no dependence on the parent address. -/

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

open UniqueCFT.Report (Law)
open Survey.History (embed support_mono)
open Meet.Erase (inputs rows)
open Entry (Ring support sample Output)
open Letter.Packet.Field.Overlap (marginal)

variable [Nonempty A] {K₀ : Channel (width m) A}
    {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

open Expense (pointKernel)
variable {z v a : Site}

omit [Nonempty A] in
theorem point_value (h : z ∈ S) (u : A → ℝ) (w : ↥S → A) :
    value (pointKernel A ⟨z,h⟩) u w = u (w ⟨z,h⟩) := by
  simp [value,pointKernel]

omit [Nonempty A] in
theorem point_follows (h : z ∈ S) (h' : v ∈ S) (he : v = a+z) (u : A → ℝ) :
    follows a (value (pointKernel A ⟨z,h⟩) u) (value (pointKernel A ⟨v,h'⟩) u) := by
  intro w
  rw [point_value,point_value]
  exact congrArg u (congrArg w he.symm)

def parent (z : Site) (u : A → ℝ) (x : Output A (single z)) := u (x ⟨z,mem_singleton_self _⟩)

def oneSite (z : Site) : A ≃ Output A (single z) where
  toFun a _ := a
  invFun x := x ⟨z,mem_singleton_self _⟩
  left_inv _ := rfl
  right_inv x := by
    funext i
    exact congrArg x (Subtype.ext (mem_singleton.mp i.property).symm)

omit [Nonempty A] in
theorem parent_value (h : support K₀ (single z) ⊆ S) (u : A → ℝ) (w : Site → A) :
    value (sample K₀ (single z) h) (parent z u) (view S w) =
      (K₀.rule (fun j => w (width m • z + j.val))).mean u := by
  symm
  refine Fintype.sum_equiv (oneSite z) _ _ fun x => congrArg (· * u x) ?_
  change _ = ∏ i : ↥({z} : Finset Site), (K₀.rule (fun j => w
    (width m • i.val + j.val))).mass x
  symm
  rw [Fintype.prod_eq_single (⟨z,mem_singleton_self _⟩ : ↥({z} : Finset Site))]
  intro i hi
  exact (hi (Subtype.ext (mem_singleton.mp i.property))).elim

omit [Nonempty A] in
theorem parent_follows (h : support K₀ (single z) ⊆ S)
    (h' : support K₀ (single v) ⊆ S) (he : v = a+z) (u : A → ℝ) :
    follows (width m • a) (value (sample K₀ (single z) h) (parent z u))
      (value (sample K₀ (single v) h') (parent v u)) := by
  intro w
  rw [parent_value,parent_value]
  rw [he,smul_add]
  simp only [add_assoc]

omit [Nonempty A] [Fintype A] in
theorem follows.prod {f g f' g' : (↥S → A) → ℝ} (hf : follows a f f')
    (hg : follows a g g') : follows a (f*g) (f'*g') := by
  intro w
  rw [Pi.mul_apply,Pi.mul_apply,hf w,hg w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
