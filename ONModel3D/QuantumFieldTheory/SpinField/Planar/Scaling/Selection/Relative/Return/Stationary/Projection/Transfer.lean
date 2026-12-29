module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! The transfer used at the actual center potential is the block
sum followed by the full, unaveraged posterior. Its real part is
the reduced block operator used to construct the original split. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.Action Reference.Action.Series MvPowerSeries
open Meet.Restart.Layer (advance block gradient)
open Packet.Field

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r)

def packetTransfer :
    Series (Fin r) ↥(v.U.Sym v.fixed) →ₗ[MvPowerSeries (Fin r) ℝ]
      Series (Fin r) ↥(v.U.Sym v.fixed) :=
  (linear (F := ↥(v.U.Sym v.fixed)) (v.U.C v.estimates)).comp
    ((lift (s.dynamics.T s.dynamics.potential)).comp
      (linear (E := ↥(v.U.Sym v.fixed)) ((block v.fixed v.homogeneous).comp (v.U.I v.fixed))))

theorem packetTransfer_zero (w : Series (Fin r) ↥(v.U.Sym v.fixed)) :
    term 0 (packetTransfer s w) = v.U.reduced v.homogeneous v.estimates (term 0 w) := by
  have hT := (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.start
  simp only [packetTransfer,LinearMap.comp_apply,term_linear,lift_term,Finsupp.antidiagonal_zero,
    Finset.sum_singleton,hT,Meet.Restart.Layer.Cubic.reduced,advance]

def packetGradient (i : Site) : ↥(v.U.Sym v.fixed) →ₗ[ℝ] LocalTest.regular v.fixed :=
  (gradient v.homogeneous v.estimates i).comp (v.U.I v.fixed)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
