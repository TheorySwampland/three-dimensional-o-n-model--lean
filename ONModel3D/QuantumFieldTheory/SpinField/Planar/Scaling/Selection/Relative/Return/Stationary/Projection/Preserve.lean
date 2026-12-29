module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Transfer

/-! The unaveraged block posterior preserves the actual root-gradient
kernel for the common finite-group packet, at every coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series MvPowerSeries
open Meet.Restart.Layer (block gradient gradient_unit)
open Packet.Field Finset

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r)

theorem packetTransfer_gradient (w : Series (Fin r) ↥(v.U.Sym v.fixed))
    (i : Site) (d : Fin r →₀ ℕ) :
    packetGradient (v := v) i (term d (packetTransfer s w)) =
      ∑ a ∈ antidiagonal d, gradient v.homogeneous v.estimates i
        (s.dynamics.T s.dynamics.potential a.1
          (block v.fixed v.homogeneous (v.U.I v.fixed (term a.2 w)))) := by
  let hT := s.dynamics.posterior s.dynamics.potential s.dynamics.initial
  have hinv (a : Fin r →₀ ℕ) (x : ↥(v.U.Sym v.fixed)) (g) :
      v.U.onTest v.fixed g (s.dynamics.T s.dynamics.potential a
        (block v.fixed v.homogeneous (v.U.I v.fixed x))) =
      s.dynamics.T s.dynamics.potential a (block v.fixed v.homogeneous (v.U.I v.fixed x)) := by
    rw [v.U.onTest_posterior v.estimates hT s.dynamics.invariant,
      v.U.onTest_block,v.U.invariant]
  simp only [packetTransfer,packetGradient,LinearMap.comp_apply,term_linear,lift_term,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [v.U.project,v.U.reynolds_fixed v.fixed _ (hinv a.1 (term a.2 w)),
    map_sub,map_smul,gradient_unit,smul_zero,sub_zero]

theorem packetTransfer_preserves_gradient (j : Fin r) (w : Series (Fin r) ↥(v.U.Sym v.fixed))
    (hw : ∀ d, packetGradient (v := v) 0 (term d w) = 0)
    (i : Site) (d : Fin r →₀ ℕ) :
    packetGradient (v := v) i (term d (packetTransfer s w)) = 0 := by
  have hT := s.dynamics.posterior s.dynamics.potential s.dynamics.initial
  obtain ⟨V,hV⟩ := hT.deleted i
  rw [packetTransfer_gradient s]
  exact sum_eq_zero fun a _ => posterior_gradient_kernel v.screen v.homogeneous hT hV
    (v.U.I v.fixed (term a.2 w)) (hw a.2) j a.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
