module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Resolve

/-! Finite products of formal local tests and their posterior splitting defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Restart.Layer (shiftMap unitTest)
open Letter.Packet.Field

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)

def combine (_s : Low.Setup v r) (J : List Test) : Test :=
  J.foldr blend (embed (unitTest v.estimates))

def groupedSeries (s : Low.Setup v r) {I : Type*} (J : List I) (g : I → Test) (x : I → Site) : Test :=
  combine s (J.map fun i => linear (shiftMap v.fixed v.homogeneous (x i)) (g i))

def splitError (s : Low.Setup v r) {I : Type*} (J : List I) (f : Test) (g : I → Test) (x : I → Site) : Test :=
  posterior s (blend f (groupedSeries s J g x)) -
    blend (posterior s f) (posterior s (groupedSeries s J g x))

@[simp] theorem combine_nil : combine s [] = embed (unitTest v.estimates) := rfl

theorem combine_cons (f : Test) (J : List Test) :
    combine s (f :: J) = blend f (combine s J) := rfl

theorem groupedSeries_cons {I : Type*} (i : I) (J : List I) (g : I → Test) (x : I → Site) :
    groupedSeries s (i :: J) g x =
      blend (linear (shiftMap v.fixed v.homogeneous (x i)) (g i)) (groupedSeries s J g x) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
