module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! The mixed transfer of two compatible boards gives the thermal trace of
their assembled spatial graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance.Heat.Board
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical BigOperators

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {d : Double X} {e : Double Y} {f : Fin 2 → Z → Z} {E : d.Site ⊕ e.Site ≃ Z}
    {γ : ∀ j, d.Cut j ≃ e.Cut j}

theorem state_vertical (n : ℕ) (E : d.Site ⊕ e.Site ≃ Z)
    (u v : d.SpinTable n × e.SpinTable n) :
    Kernel.vertical betaChi (Angular.canonical n) u.1 v.1 *
      Kernel.vertical betaChi (Angular.canonical n) u.2 v.2 =
      Kernel.vertical betaChi (Angular.canonical n) (state n E u) (state n E v) := by
  unfold Kernel.vertical
  rw [← E.prod_comp (fun z => Kernel.bond betaChi (Angular.canonical n (state n E u z)) (Angular.canonical n (state n E v z))),
    Fintype.prod_sum_type]
  simp only [state_left,state_right]

theorem Compatible.horizontal_weight [DecidableEq Z] (h : Compatible d e f E γ) (n : ℕ)
    (u : d.SpinTable n) (v : e.SpinTable n) :
    d.weight n u * e.weight n v *
      (∑ y, Layer.openLegs n (d.bind 1) (d.bind 0) u y *
        Layer.openLegs n (e.bind 1) (e.bind 0) v (ports n γ y)) =
      (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
        (Kernel.half betaChi (Angular.canonical n) (f 0) (f 1) (state n E (u,v)))^2 := by
  rw [openLegs_ports,pow_two,Cycle.half_mul_half,Finset.prod_mul_distrib]
  change _ = (Fintype.card (Z → Angular.Bits n) : ℝ)⁻¹ *
    ((∏ z, Double.bond n (state n E (u,v) z) (state n E (u,v) (f 0 z))) *
      (∏ z, Double.bond n (state n E (u,v) z) (state n E (u,v) (f 1 z))))
  rw [h.horizontal n u v 0,h.horizontal n u v 1,Double.weight,Double.weight]
  have hcard := Fintype.card_congr (state n E)
  rw [Fintype.card_prod] at hcard
  rw [← hcard,Nat.cast_mul,_root_.mul_inv_rev]
  ring

theorem Compatible.layer_trace [DecidableEq Z] (h : Compatible d e f E γ) (n : ℕ) (L : ℕ+) :
    ((mix (d.layer n) (e.layer n ∘ ports n γ))^L.val).trace =
      Thermal.Matrix.Z n L (f 0) (f 1) :=
  Joint.layer_trace n L d e γ (state n E) (f 0) (f 1) (state_vertical n E) (h.horizontal_weight n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
