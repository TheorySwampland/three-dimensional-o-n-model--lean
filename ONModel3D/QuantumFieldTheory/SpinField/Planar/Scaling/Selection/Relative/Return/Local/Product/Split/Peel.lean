module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Formal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Swap

/-! Move the head of a fine product to the origin before splitting it.
The rest of the defect stays in the original coarse coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Restart.Layer (shiftMap shiftMap_add shift_unit unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "P" => posterior s

private theorem shift_add_apply (u w : Site) (f : Test) :
    linear (S u) (linear (S w) f) = linear (S (u+w)) f := by
  apply Series.ext
  intro c
  rw [term_linear, term_linear, term_linear, shiftMap_add, LinearMap.comp_apply]

theorem groupedSeries_shift {I : Type*} (J : List I) (g : I → Test) (x : I → Site)
    (u : Site) :
    linear (S u) (groupedSeries s J g x) = groupedSeries s J g (fun i => u+x i) := by
  induction J with
  | nil =>
    change linear (S u) (embed (unitTest v.estimates)) = embed (unitTest v.estimates)
    rw [linear_embed, shift_unit]
  | cons i J ih =>
    rw [groupedSeries_cons, Pair.shift_blend, shift_add_apply, ih, groupedSeries_cons]

theorem splitError_translate {I : Type*} (J : List I) (f : Test) (g : I → Test)
    (x : I → Site) (u : Site) :
    linear (S u) (splitError s J f g x) =
      splitError s J (linear (S (width m • u)) f) g (fun i => width m • u + x i) := by
  have ht (F : Test) : P (linear (S (width m • u)) F) = linear (S u) (P F) :=
    posterior_translate_series s u F
  rw [splitError, map_sub, Pair.shift_blend, ← ht, ← ht, ← ht, Pair.shift_blend,
    groupedSeries_shift, splitError]

def stepError {I : Type*} (J : List I) (g : I → Test) (y : I → Site) : Test :=
  P (groupedSeries s J g (fun i => width m • y i)) -
    groupedSeries s J (fun i => P (g i)) y

@[simp] theorem stepError_nil {I : Type*} (g : I → Test) (y : I → Site) :
    stepError s [] g y = 0 := by
  have h : P (embed (unitTest v.estimates)) = embed (unitTest v.estimates) := by
    apply Series.ext
    intro d
    rw [posterior, lift_embed, term_embed]
    exact (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.fixed d
  change P (embed (unitTest v.estimates)) - embed (unitTest v.estimates) = 0
  rw [h, sub_self]

theorem stepError_cons {I : Type*} (i : I) (J : List I) (g : I → Test) (y : I → Site) :
    stepError s (i :: J) g y =
      linear (S (y i)) (splitError s J (g i) g (fun j => width m • (y j-y i))) +
      blend (linear (S (y i)) (P (g i))) (stepError s J g y) := by
  rw [splitError_translate, splitError, stepError, groupedSeries_cons, groupedSeries_cons]
  have hpos (j : I) : width m • y i + width m • (y j-y i) = width m • y j := by
    rw [← smul_add, add_comm (y i), sub_add_cancel]
  simp only [hpos]
  have ht := posterior_translate_series s (y i) (g i)
  change P (linear (S (width m • y i)) (g i)) = linear (S (y i)) (P (g i)) at ht
  rw [ht, stepError, ← Pair.multiplySeries_apply _ (_ - _), map_sub,
    Pair.multiplySeries_apply, Pair.multiplySeries_apply]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
