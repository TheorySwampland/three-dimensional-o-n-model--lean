module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Area

/-! Uniform thermal estimates on the comparison window. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab
open Pressure.Thermal.Pillow (four)
open scoped Matrix.Norms.L2Operator

/-- The inner and outer pillow and every flat periodic section in the same range. -/
structure Ready (K B u : ℝ) (m : ℕ+) : Prop where
  tiles : ∀ d a b c t : ℕ+, Range m B d → Range m B a → Range m B b → Range m B c →
    Range m B t → ∀ᶠ n in atTop,
      (|Real.log (Z n d a b c t four) - innerArea d a b c*t.val*Flat.pressure| ≤ K*t.val+u*m.val ∧
        Real.log (Z n d a b c t four) - t.val*Real.log (rate n d a b c four) ≤ u*m.val) ∧
      (|Real.log (Z n d a b c t fourᶜ) - outerArea d a b c*t.val*Flat.pressure| ≤ K*t.val+u*m.val ∧
        Real.log (Z n d a b c t fourᶜ) - t.val*Real.log (rate n d a b c fourᶜ) ≤ u*m.val)
  flat : ∀ V T w : ℕ+, Range m B V → Range m B T → Range m B w →
    ∀ᶠ n in atTop,
      |Real.log (Flat.Z n V T w) - (T.val : ℝ)*w.val*V.val*Flat.pressure| ≤ u*m.val ∧
        0 ≤ Real.log (Flat.Z n V T w) - V.val*Real.log ‖Flat.layer n T w‖ ∧
        Real.log (Flat.Z n V T w) - V.val*Real.log ‖Flat.layer n T w‖ ≤ u*m.val

theorem ready : ∃ K : ℝ, 0 ≤ K ∧ ∀ {B u : ℝ}, 0 < B → 0 < u →
    ∀ᶠ m in Cylinder.Shape.widths, Ready K B u m := by
  obtain ⟨K,hK,htiles⟩ := Pressure.Thermal.Pillow.bound
  refine ⟨K,hK,?_⟩
  intro B u hB hu
  filter_upwards [htiles hB hu, Pressure.Thermal.periodic hB hu] with m ht hf
  refine ⟨?_,?_⟩
  · intro d a b c t hd ha hb hc hT
    filter_upwards [ht d a b c t hd.1 hd.2 ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hT.1 hT.2] with n hn
    exact ⟨⟨hn.1.1,hn.1.2.2⟩,⟨hn.2.1.1,hn.2.1.2.2⟩⟩
  · intro V T w hV hT hw
    exact hf V T w hV.1 hT.1 hw.1 hV.2 hT.2 hw.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
